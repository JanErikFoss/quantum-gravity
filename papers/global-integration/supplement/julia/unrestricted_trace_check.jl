module CheckUnrestrictedTrace
using Test, LinearAlgebra
include("unrestricted_trace.jl")
using .UnrestrictedTrace
include("edge_trace.jl")
using .EdgeTrace
function check()
    w=[1.0,0.25,0.5]
    E=[[1+2im 3-4im; 1 2; -im 3im],[3+2im 2;0 -1;1 -1]]
    G=branch_gram(E,w)
    @test isposdef(G)
    @test sum(branch_fraction(E,w,i) for i=1:2)≈1
    @test branch_fraction(E,w,1;signs=1)≈branch_fraction(E,w,1)/2
    for m=-7:7
        gram=zeros(ComplexF64,2,2)
        for e in E,j in axes(e,1)
            # The two identical rows are the one-polarity contributions.
            r=ComplexF64.(e[j:j,:])./sqrt(2)
            a=edge_rows([r;r],m).oriented
            gram.+=w[j]*(a'*a)
        end
        @test gram≈G
    end
    @test_throws DomainError branch_fraction([E[1]-E[1]],w,1)
    @test_throws DomainError branch_gram(E,-w)
    for a=-7:7
        h=hypot(1,a)/20
        @test abs(h*sum(abs2(packet_factor(h*v,a)) for v=-200:200)-1)<2e-14
    end
    for s in (0//1,1//4,49//100)
        @test s-5 < s-5//2 < -2
    end
end

# Theorem 3. Each column must use its own leading intensity.
function symbol_normalization()
    w = [1, 2]
    # Two reversal pairs, two positions and the symbols 1, 2, 0 and 1+i.
    rows = [hcat(v, 2v, zero(v), (1 + im) * v) for v in ([1, 2], [2, 3])]
    gram = branch_gram(rows, w)
    @test real.(diag(gram)) == [62, 248, 0, 124]
    # Reusing the identity denominator for column two would give total mass 4.
    @test real(gram[2, 2]) == 4 * real(gram[1, 1])
    for column in (1, 2, 4)
        per_sign = [branch_fraction(rows, w, i; column, signs=1) for i in 1:2]
        @test per_sign ≈ [9, 22] ./ 62
        @test 2 * sum(per_sign) ≈ 1
    end
    @test_throws DomainError branch_fraction(rows, w, 1; column=3)
end

function packets()
    for N in (32,64,128)
        j=collect(0:N-1)
        w=normalize(complex.(1 .+cospi.(2j/N),sinpi.(2j/N)))
        a=(1 .+0.1cospi.(2j/N)).*cispi.(j/2)
        b=(1 .-0.1cospi.(2j/N)).*cispi.(-j/2)
        U=packet_map(a+b,w)
        keep=abs.(j.-N÷4).<N÷8
        @test norm(U)≈norm(a+b)
        @test norm(packet_adjoint(U,w)-(a+b))<1e-11
        @test norm(packet_adjoint(U.*keep,w)-a)<1e-11
        # Check destructive interference before separating branches
        @test iszero(norm(packet_map(a-a,w)))
        @test norm(abs2.(U)-abs2.(packet_map(a,w))-abs2.(packet_map(b,w)))<1e-10
    end
end

# Section 5. Perturb squared edge lengths directly, without re-solving any
# stationary equations. The five vertices are P, Q, i, j, k in that order.
# Only PQ changes along this family. The sign of t selects the orientation.
function wing_lengths(t)
    X = BigFloat[2//5  1//3          0  1  0
                 1//4  1//2          0  0  1
                 2    -3*cosh(t)     0  0  0
                 0    -3*sinh(t)     0  0  0]
    metric = Diagonal([1, 1, 1, -1])
    [dot(u - v, metric * (u - v)) for u in eachcol(X), v in eachcol(X)]
end

# Independent formulas for the oriented action and its predicted derivatives.
# The upper triangle of p stores one component per unordered squared edge.
function cell_action(L, orientation)
    gram(a, rest) = [(L[a,i] + L[a,j] - L[i,j]) / 2 for i in rest, j in rest]
    volume = orientation * sqrt(-det(gram(1, 2:5)))
    action = zero(eltype(L))
    p = zero(L)
    for i in 1:4, j in (i+1):5
        face = setdiff(1:5, (i, j))
        G = gram(first(face), [face[2:3]; i; j])
        R = G[1:2, 1:2]
        twice_area = sqrt(det(R))
        # Project the opposite vertices normal to the triangle.
        D = G[3:4, 3:4] - G[3:4, 1:2] * (R \ G[1:2, 3:4])
        @assert min(D[1,1], D[2,2]) > 0
        theta = -asinh(volume * sign(D[1,2]) / (twice_area * sqrt(D[1,1] * D[2,2])))
        action += theta * twice_area / 2
        for k in face
            a, b = setdiff(face, (k,))
            p[a,b] += theta * (L[a,k] + L[b,k] - L[a,b]) / (8 * twice_area)
        end
    end
    return action, p
end

function signed_momenta()
    step = BigFloat("1e-33")
    tol = BigFloat("1e-34")
    for t in BigFloat[1//1024, 1//4096, -1//8192]
        L = wing_lengths(t)
        function displaced(i, j, h)
            M = copy(L)
            M[i,j] += h
            M[j,i] += h
            return cell_action(M, sign(t))
        end
        derivative(f, i, j) = (f(displaced(i, j, step)) - f(displaced(i, j, -step))) / (2step)
        _, p = cell_action(L, sign(t))
        @test iszero(norm(p + last(cell_action(L, -sign(t)))))
        for i in 1:4, j in (i+1):5
            @test abs(derivative(first, i, j) - p[i,j]) < tol
        end
        # Mixed derivatives for disjoint edges agree in both orders.
        H = derivative(last, 3, 4)
        @test abs(H[1,2] - derivative(last, 1, 2)[3,4]) < tol
        @test abs(H[1,5] - derivative(last, 1, 5)[3,4]) < tol
        @test abs(H[1,2]) > 1 && abs(H[1,5]) > 1
    end
    # The leading action is cubic as the cell collapses on this path.
    value(t) = first(cell_action(wing_lengths(t), sign(t)))
    h = BigFloat("1e-10")
    @test abs(value(2h) / value(h) - 8) < BigFloat("1e-12")
end

@testset "Exterior Gram, packet normalization and signed momenta" begin
    check()
    symbol_normalization()
    packets()
    setprecision(BigFloat, 384) do
        @testset "Cell momenta near a fold" begin
            signed_momenta()
        end
    end
end
end
