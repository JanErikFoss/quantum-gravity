using LinearAlgebra, DelimitedFiles, Test

length(ARGS) in (2, 3) || error("Expected source directory, new output directory and optional --wide")
wide = length(ARGS) == 3
wide && ARGS[3] != "--wide" && error("Unknown integration rule")
include(joinpath(abspath(ARGS[1]), "audit_slab_overlap_channel.jl"))

function export_reference(output; wide=false)
    ispath(output) && error("Choose a new output directory to preserve existing results")
    mkpath(output)
    BLAS.set_num_threads(1)
    setprecision(BigFloat, 320)
    geometry = pc_packet_reference(pc24_rational_embedding())
    patch = geometry.P
    spins = pcop_uniform(patch, :uniform)
    left = findall(t -> 9 in t, patch.boundary)
    right = findall(t -> 10 in t, patch.boundary)
    @test sort([left; right]) == collect(1:12)
    nodes, radius = wide ? (100, 16.0) : (76, 13.0)
    lib = pcop_library(3; N=nodes, R=radius, gamma=0.4, X=Float64.(geometry.K.X))
    println("Radial rule ", (nodes, radius), ", exterior ", patch.boundary)
    stages = (("coarse", patch.base, 2), ("middle", patch.F.cells, 94), ("final", patch.S.cells, 97))
    for (label, cells, count) in stages
        res = pcop_exact(cells, patch.boundary, spins, lib, 4, 3)
        @test res.total == count
        raw = pc_witness_operator(res.M, left, right)
        println(label, " histories ", res.total, ", raw norm ", norm(raw))
        if label == "coarse"
            seam = pc_channel_coarse_seam(patch, spins, 4, 3, lib, left, right)
            residual = norm(seam.L * seam.R - raw) / norm(raw)
            println("Separator capacity ", seam.capacity, ", relative residual ", residual)
            @test seam.capacity == 5
            @test residual < 1e-12
        end
        A = raw / norm(raw)
        writedlm(joinpath(output, label * ".tsv"), [real(A) imag(A)])
    end
    V = pc_channel_geometric_span(geometry, right, spins)
    writedlm(joinpath(output, "tangent.tsv"), [real(V) imag(V)])
end

export_reference(ARGS[2]; wide=wide)
