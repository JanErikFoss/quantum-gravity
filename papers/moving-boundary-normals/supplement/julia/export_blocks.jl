# Convert a trusted local run to portable text, without persisting Julia objects.
using DelimitedFiles, Serialization, LinearAlgebra, Test

include(joinpath(@__DIR__, "test_moving_boundary.jl"))
include(joinpath(@__DIR__, "test_joint_boundary.jl"))

function export_blocks(run_dir, target)
    load(name) = deserialize(joinpath(run_dir, name * ".jls"))
    flat, curved, regge, saved = load.(("flat", "curved", "regge", "moving"))
    mkpath(target)
    for (i, key) in enumerate(sort(collect(keys(saved))))
        u, v = key
        charts = (v == -1 ? flat[u] : curved[v]).charts
        a, b = saved[key].stages
        geometry = regge[key]
        stem = joinpath(target, "case_$i")
        writedlm(stem * "_axes.tsv", [u v])
        writedlm(stem * "_R.tsv", a.R)
        writedlm(stem * "_D.tsv", saved[key].target)
        if key == (0.0, 0.0)
            reference = geometry.rankone
            axis = normalize(reference[:, argmax(abs.(diag(reference)))])
            writedlm(stem * "_axis.tsv", axis)
        end
        for bulk in (false, true)
            bulk && key != (0.0, 0.0) && continue
            fine = joint66(b, geometry.c, charts[2][1]; bulk)
            coarse = joint66(a, geometry.a, charts[1][1]; bulk)
            delta = fine - coarse
            suffix = bulk ? "_bulk.tsv" : "_length.tsv"
            writedlm(stem * suffix, [real(delta) imag(delta)])
        end
    end
end

if abspath(PROGRAM_FILE) == @__FILE__
    length(ARGS) == 2 || error("Usage: export_blocks.jl run_directory text_directory")
    export_blocks(ARGS...)
end
