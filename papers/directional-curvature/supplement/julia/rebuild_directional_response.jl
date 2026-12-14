# Run from the assembled supplement as described in its README.
include("test_attachment_subsets.jl")

# Rebuild the geometry and both stationary actions on each displacement.
# The after-minus-before convention and positive trace fix the damping sign.
function normalized_action(part, x, gamma, scale)
    curved = geometry69(part, x)
    models = charts69(part, curved).models
    increments = map(1:2) do i
        model = models[i]
        side = i == 1 ? curved.a : curved.c
        problem = bulk_problem(model.P, model.A, side, gamma)
        bulk_solve(problem; steps=4).exact
    end
    return (curved.change + (increments[2] - increments[1]) / (im * gamma / 2)) / scale
end

function rebuild_response()
    BLAS.set_num_threads(1)
    setprecision(BigFloat, 384)
    gamma = 0.3

    # At the original flat endpoint all squared lengths follow directly
    # from pc_packet_geometry(). No serialized geometry or response is read.
    fixture = glued_fixture()
    flat = (; s=(; q=fixture.q, solved=fixture.q))
    (; part, g) = partial70(fixture, flat, 3)
    @test Set(pc24_inventory(part.P.base).ext) == Set(pc24_inventory(part.P.S.cells).ext)
    @test length(part.E) == length(part.Ee) == 20
    scale = tr(g.D)
    @test scale > 0
    models = charts69(part, g).models
    corrections = [predict70(models[i], slope70(part, g, i), gamma, scale).R for i in 1:2]
    Q = (g.D + corrections[2] - corrections[1]) / scale
    @test Q ≈ transpose(Q)
    spectrum = eigen(Symmetric(imag(Q)))
    action(x) = normalized_action(part, x, gamma, scale)
    center = action(zeros(BigFloat, size(Q, 1)))
    println("Trace ", scale, ", normalized center ", center)
    @test abs(center) < 1e-24

    # Extremal eigenvectors select directions only. The displaced solves
    # below use neither the eigenvalues nor stored action differences.
    B = zeros(2, 2)
    reference = (0.079449567 - 0.049736565im, 0.026498798 + 0.016753556im)
    for (row, j) in enumerate((1, size(Q, 1)))
        v = spectrum.vectors[:, j]
        estimates = ComplexF64[]
        for h in (big"2e-6", big"1e-6", big"5e-7")
            x = h * BigFloat.(v)
            value = (action(x) + action(-x) - 2 * center) / h^2
            push!(estimates, value)
            println("Direction ", j, ", h = ", Float64(h), ", curvature ", last(estimates))
        end
        coarse, fine, finer = estimates
        first_pair = (4 * fine - coarse) / 3
        second_pair = (4 * finer - fine) / 3
        predicted = dot(v, Q * v)
        println("Extrapolations ", first_pair, ", ", second_pair, ", prediction ", predicted)
        @test maximum(abs.(estimates .- reference[row])) < 1e-6
        @test abs(first_pair - predicted) < 1e-7
        @test abs(second_pair - first_pair) < 1e-7
        B[row, :] = [real(first_pair), imag(first_pair)]
    end
    @test B[1, 2] < 0 < B[2, 2]

    # The smaller singular value equals |det B| divided by the larger one.
    tau = sum(abs2, B)
    distance = abs(det(B)) / sqrt((tau + sqrt(tau^2 - 4 * det(B)^2)) / 2)
    println("Distance to rank one ", distance)
    @test abs(distance - 0.027941633) < 1e-7
    @test distance ≈ last(svdvals(B))
end

@testset "Directional curvature from rational coordinates" begin
    rebuild_response()
end
