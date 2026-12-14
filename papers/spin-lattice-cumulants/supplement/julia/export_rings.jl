# Reconstruct the numerical comparison and export a portable summation problem.
using DelimitedFiles
include(joinpath(@__DIR__, "audit_translation_closed_spin_carrier.jl"))

function export_ring(prefix, cells, dir)
    orbit = primitive_closed_carrier(cells)
    modes = [deserialize(prefix * ".$m.jls") for m in orbit.modes]
    opposite = deserialize(prefix * ".-1.jls")
    n = first(modes).n
    cap = bloch_cap_area(continuum_fem_setup(), [0.,0.,2pi*n/cells], n)
    J = 200_000
    stride = matched_translation_stride(modes, opposite, orbit.F, cap, J, 40.)
    F = stride * orbit.F
    support = cap_multiband_support(cap, F, Matrix{Int}(I,12,12), 3, J;
                                    groups=((1,2,3,4),), keep_incidence=true)
    z = translation_closed_precision(modes, opposite, F, J)
    drive = energy_scale_tensor_sources(z.A, z.d1).drive
    reduced = compact_reciprocal_reduce(Symmetric(support.B' * real(z.A) * support.B))
    B = support.B * reduced
    walls = cap_wall_primitive_rows(support)
    mkpath(dir)
    for (label, data) in (("precision",z.A), ("drive",drive))
        writedlm(joinpath(dir, label * ".tsv"), [real(data) imag(data)])
    end
    writedlm(joinpath(dir, "basis.tsv"), B)
    writedlm(joinpath(dir, "walls.tsv"), [round.(Int,walls.F) floor.(Int,walls.t)])
    writedlm(joinpath(dir, "incidence.tsv"), support.incidence)
    writedlm(joinpath(dir, "stride.tsv"), [stride])
end

function primitive_row(prefix, cells, J)
    orbit = primitive_closed_carrier(cells)
    modes = [deserialize(prefix * ".$m.jls") for m in orbit.modes]
    opposite = deserialize(prefix * ".-1.jls")
    n = first(modes).n
    cap = bloch_cap_area(continuum_fem_setup(), [0.,0.,2pi*n/cells], n)
    support = cap_multiband_support(cap, orbit.F, Matrix{Int}(I,12,12), 3, J;
                                    groups=((1,2,3,4),))
    z = translation_closed_precision(modes, opposite, orbit.F, J)
    drive = energy_scale_tensor_sources(z.A, z.d1).drive
    b = reciprocal_wall_fourth_bound((; z.A, drive), support; projected=(cells==8))
    return (cells, J, b.radius, b.alias_at_radius, b.wall_at_radius, b.unrestricted_logbound)
end

if abspath(PROGRAM_FILE) == @__FILE__
    BLAS.set_num_threads(1)
    setprecision(BigFloat,256)
    length(ARGS) == 3 || error("Usage: export_rings.jl prefix8 prefix12 directory")
    ispath(ARGS[3]) && error("Choose a new output directory.")
    rows = Tuple[]
    for (cells, prefix) in zip((8,12), ARGS[1:2])
        export_ring(prefix, cells, joinpath(ARGS[3], string(cells)))
        native_translation_closed(prefix,cells,[200_000],[104.]; target=40.,scaled=true)
        native_translation_closed(prefix,cells,[100_000,200_000],[84.];
                                  dual=true,scaled=true,projected=(cells==8))
        for J in (100_000, 200_000)
            push!(rows, primitive_row(prefix, cells, J))
        end
    end
    open(joinpath(ARGS[3],"primitive.tsv"),"w") do io
        println(io, "sites\tJ\tradius\tlogalias\tlogwall\tunrestricted_logbound")
        for row in rows
            println(io, join(row, '\t'))
        end
    end
end
