using Serialization, LinearAlgebra, DelimitedFiles
include("audit_native_spectator_memory.jl")

function export_memory(paths, directory)
    ispath(directory) && error("Choose a new output directory")
    left, right, joined, direct = deserialize.(paths)
    @assert [x.tag.steps for x in (left,right,joined,direct)] == [8,16,24,48]
    @assert all(x.tag.cells == left.tag.cells for x in (right,joined,direct))
    println("Parameters ", (left.tag.n, left.tag.cells, left.tag.J))
    mkpath(directory)
    function save(name, matrix)
        println(name," ",size(matrix))
        writedlm(joinpath(directory, name * ".tsv"), [real(matrix) imag(matrix)])
    end
    function observe(c, ref, scan)
        save("input", c.input_covariance)
        save("tensor", c.cut_axes[:,c.t])
        save("incoming", c.incoming_kernel)
        save("last", c.right_kernel)
        save("bulk8", c.bulk_left_kernel)
        save("bulk16", c.bulk_kernel)
        save("source", c.input_source)
        save("gram", ref.gram)
        ix = c.cap_indices
        raw = rewindow_compact_kernel(direct,c.window)
        save("direct48", transpose(c.cap_chart) * raw[ix,ix] * c.cap_chart)
        flush(stdout)
        audit_spectator_memory(c,ref,scan;slabs=2)
        for order in (:alternating,:reverse)
            audit_spectator_memory(c,ref,scan;slabs=4,sequence=order,direct=direct)
            audit_spectator_memory(c,ref,scan;slabs=64,sequence=order)
        end
    end
    audit_reduced_sectors(left,right,joined; windows=(1/16,),occupation_audit=observe)
end

if abspath(PROGRAM_FILE) == @__FILE__
    length(ARGS) == 5 || error("Usage: export_memory.jl left right joined direct new_directory")
    BLAS.set_num_threads(1)
    export_memory(ARGS[1:4], last(ARGS))
end
