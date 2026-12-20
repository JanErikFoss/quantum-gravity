"""
Finite checks for Absolute convergence of Lorentzian EPRL spin foams
under subdivision and gluing. Run with Julia 1.12.3 and the standard library.
These controls do not estimate an infinite sum or its tail constant.
"""
module ConvergenceChecks

using LinearAlgebra
using Test

# a and b are dimensions. Order each basis from highest weight down.
pair_dimensions(a, b) = abs(a-b)+1:2:a+b-1
lower(d) = diagm(-1 => [sqrt(i*(d-i)) for i in 1:d-1])

function coupled_basis(a, b, l)
    L = kron(lower(a), I(b)) + kron(I(a), lower(b))
    weight = [a+b-2-2*(i+j) for i in 0:a-1 for j in 0:b-1]
    high = findall(==(l-1), weight)
    kernel = nullspace(Matrix(L'[:, high]); atol=1e-12)
    @assert size(kernel, 2) == 1
    Q = zeros(a*b, l)
    Q[high, 1] = kernel[:, 1]
    for k in 1:l-1
        Q[:, k+1] = L * Q[:, k] / sqrt(k*(l-k))
    end
    Q
end

@testset "Unit singlets, raw edge metric and pair trace" begin
    for (a,b,c,d) in [(2,2,2,2),(3,3,3,3),(3,4,5,4),(1,3,4,2),(2,4,3,5)]
        ls = intersect(pair_dimensions(a,b), pair_dimensions(c,d))
        raw = zeros(a*b*c*d, length(ls))
        predicted = zeros(a*b, a*b)
        for (i,l) in enumerate(ls)
            A, B = coupled_basis(a,b,l), coupled_basis(c,d,l)
            metric = reverse(Matrix(Diagonal([(-1)^k for k in 0:l-1])); dims=2)
            raw[:, i] = vec(A * metric * B' / l)
            predicted += A * A' / l
        end
        D = Diagonal(collect(ls))
        @test raw' * raw ≈ inv(D) atol=2e-13
        P = raw * D * raw'
        @test P * P ≈ P atol=2e-13
        # Compute the invariant projector independently from total angular momentum.
        dims = (a,b,c,d)
        L = sum(reduce(kron, [j == i ? lower(x) : Matrix{Float64}(I,x,x)
                              for (j,x) in enumerate(dims)]) for i in 1:4)
        # vec stacks columns with the first pair varying fastest.
        order = vec(permutedims(reshape(1:prod(dims), c*d, a*b)))
        L = L[order, order]
        Z = (L' * L - L * L') / 2
        E = eigen(Symmetric(Z*Z + (L'*L + L*L')/2))
        W = E.vectors[:, abs.(E.values) .< 1e-9]
        @test W * W' ≈ P atol=1e-11
        @test norm(raw * D^2 * raw' - P) > 0.9
        partial = sum(P[r,r] for r in (k*a*b+1:(k+1)*a*b for k in 0:c*d-1))
        @test partial ≈ predicted atol=2e-12
    end
end

@testset "Axial magnetic envelope and two-axis determinant" begin
    for r in (0.03, 0.5, 2.0, 9.0), n in (0,1,2,7,20), k in 0:n, s in (0.1,0.4,0.8)
        t = -expm1(2r*(s-1)) / -expm1(-2r)
        u = exp(-2r*s) * t
        A,B = sinh(r*(1-s))/sinh(r), sinh(r*s)/sinh(r)
        @test sqrt(t*u) ≈ A atol=1e-12
        @test sqrt((1-t)*(1-u)) ≈ B atol=1e-12
        h = log(sinh(r)/r)
        @test A^k * B^(n-k) <= (1-s)^k * s^(n-k) * exp(-h*min(k,n-k)) + 1e-14
    end
    for q in (0.001,0.3,0.92), x in (0.0,0.1,0.9,1.0)
        a = sqrt(1-x^2)
        D = Diagonal([1.0,sqrt(q)])
        b,l = svdvals(D * [a x; -x a] * D).^2
        @test b*l ≈ q^2 atol=1e-14
        @test (1-b)*(1-l) ≈ (1-q)^2*x^2 atol=1e-14
    end
end

@testset "Stellar incidence, trace average and product weights" begin
    for b in 1:18, l in 1:18, D in (1,2,4,8,16,32)
        count = length(intersect(D:2D-1, pair_dimensions(l,b)))
        @test count//l <= min(1, 2b//D)
    end
    # The omitted vertex identifies a child. Its four interior nodes
    # each see three of that child's six new triangles.
    faces = [(i,j) for i in 1:5 for j in i+1:5]
    nodes = [filter(e -> c ∉ e && t ∉ e, faces) for c in 1:5 for t in 1:5 if t != c]
    @test length(nodes) == 20 && all(length(n)==3 for n in nodes)
    @test all(sum(e in n for n in nodes)==6 for e in faces)
    @test 1 - 6*(4//3)/4 == -1
    @test (2//3)*(3//2) == 1
    @test (1//2)/6/3*6 == 1//6
    # Test the six-factor inequality with shared, nonconstant factors.
    for seed in 1:3
        factors = [BigInt[1+mod(seed*i+t^2+i*t,11) for t in 0:7] for i in 1:20]
        total = big(0)
        for mask in 0:1023
            weight = big(1)
            for (i,node) in enumerate(nodes)
                index = sum(((mask >> (findfirst(==(e),faces)-1)) & 1) << (k-1)
                            for (k,e) in enumerate(node))
                weight *= factors[i][index+1]
            end
            total += weight
        end
        @test (total//1024)^6 <= prod(sum(v.^6)//8 for v in factors)
    end
end

# Costs are in twentieths. x,z are the two seam triples, y the connectors.
function triangle(mask)
    x,z,y = ([Int((mask >> (offset+j)) & 1) for j in 0:2] for offset in (0,3,6))
    enddegrees = (sum(x),sum(z))
    central = x .+ z .+ sum(y) .- y
    (1 in enddegrees || 1 in central) && return nothing
    paired = count(i -> central[i]==2 && x[i]+z[i]>0, 1:3)
    saving = max(count(==(2),enddegrees),paired)
    cost = 2*sum(enddegrees) + 4*sum(y) - 5*count(==(4),central) + 5*saving
    (sum(y), cost)
end

@testset "Bridge scales, exceptional cycles and valence budgets" begin
    rows = filter(!isnothing, triangle.(1:511))
    @test [minimum(c for (m,c) in rows if m==k) for k in 0:3] == [18,18,15,9]
    @test 5*8 + 9*10 == 130
    @test 5*18 + 10 == 100
    @test 5*22 == 110
    for V in 2:9, a in 0:20, b in 0:20, c in 0:20
        a+b >= 5 && a+2b+3c >= 5V || continue
        b+3c <= V*(V-1) && c <= binomial(V,3) || continue
        @test 18a+15b+9c >= 100
    end
    # Conditional digit count with arbitrary leading digits and carries.
    for lo in 0:5, hi in lo+1:8, v in (1,3,13,75,212)
        choices = Set(((m >> lo) % (1 << (hi-lo))) for m in max(1,v-4*2^lo):v+4*2^lo)
        @test length(choices) <= 9
    end
    # Multiply the individual exponents by 1000 to avoid round-off.
    @test 500 - 2*599 + 190 + 5 == -503
    @test 1005 - 3*599 - 3*80 == -1032
    for v in 4:100, k in 0:(v==4 ? 0 : v÷2)
        @test 1005 - 599v + 360k + 70*(v-k) <= -1032
    end
    @test 1005 - 384*6 < -1032
end

end
