# Positive-radius checks for the physical matching equations. Julia 1.12, standard libraries only.
using Test, LinearAlgebra

# Independent physical placements for two cells meeting at a planar pair.
function cell_at_pair(q, side, branch, scale)
    r = 2q / (1 + q^2)
    h = branch * (1 - q^2) / (1 + q^2)
    u = side
    time = h*u
    height = (u - h*time) / r
    @test (time - h*u) / r == 0
    @test height == r*side
    parallel = abs(h) * [3//5, 4//5]
    @test sum(abs2, parallel) + u^2 - time^2 == 1
    position = scale * [parallel; height]
    @test dot(position, position) == scale^2
    v, w = [1, 0, 0], [0, 1, 0]
    areas = [cross(v - position, w - position), -cross(v, w),
             cross(position, w), cross(v, position)]
    @test iszero(sum(areas))
    @test all(a -> !iszero(a), areas)
    # Compare the compact rotation moments against the limiting rest tuple.
    limiting = scale * [3//5, 4//5, 0//1]
    target = [cross(v - limiting, w - limiting), -cross(v, w),
              cross(limiting, w), cross(v, limiting)]
    @test maximum(sum(abs2, x - y) for (x, y) in zip(areas, target)) <= 9r^2*scale^2
    (; r, height, areas)
end

@testset "Opposite transverse signs at independently positive incidences" begin
    for k in (3, 10, 20, 48), j in (3, 9, 48), a in (-1, 1), b in (-1, 1),
        s in (big(1)//9, -big(1)//13)
        left = cell_at_pair(big(1)//big(2)^k, 1, a, s)
        right = cell_at_pair(big(1)//big(2)^j, -1, b, s)
        @test abs(left.height - right.height) == left.r + right.r
        @test left.areas != right.areas
        @test map(sign, last.(left.areas)) == map(sign, last.(right.areas))
    end
end

@testset "Connection cancellation at both singular poles" begin
    for k in (0, 4, 16, 48), pole in 1:2, i in 1:4
        q = big(1)//big(2)^k
        G = Diagonal([one(q), q])
        z = [one(q), zero(q)]
        pole == 2 && reverse!(z)
        dz = im^i * [q, 1+q]
        connection = (u, du) -> imag(dot(u, du)) / real(dot(u, u))
        @test connection(G*z, G*dz) == connection(z, dz)
    end
end

@testset "Two roots of the cone inside the physical quadrant" begin
    for k in (1, 4, 16, 32), n in 2:8
        y = big(1)//big(2)^k
        t = 2y
        h = y/n
        b = (h^2 - y^2)/t
        for x in (-h, h)
            r, a = x+y, x-y
            @test r > 0 && t > 0 && a < 0 && b < 0
            @test r*a == t*b
        end
    end
end

@testset "Forced double strip, from comparable to separated radii" begin
    for k in 0:64, a in (0, 2, 16, 48), b in (0, 1, 16, 60)
        n = big(2)^(2k)
        r, t = big(1)//big(2)^a, big(1)//big(2)^b
        d = r + t
        @test (r*t)^3 * n^3 <= (1+n*d^2)^3
        @test (r*t)^7 * n^7 <= (1+n*d^2)^7
    end
end
