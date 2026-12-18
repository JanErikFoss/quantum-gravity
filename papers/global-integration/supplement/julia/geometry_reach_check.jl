module GeometryReach
using Test,LinearAlgebra
"--local-only" in ARGS || include("separated_phase_check.jl")
include("shape_blocks.jl")
include("shape_derivative.jl")
function ranktest(alt)
    D=reference()
    C=chart(D;reverse_gauge=alt)
    B,v,_,R,J=bare(D,C,alt)
    b,_,S,A=solve_private(B,v)
    X=zeros(K,length(B),length(b))
    X[b,:]=Matrix{K}(I,length(b),length(b))
    X[v,:]=A
    E=mismatches(R,J,X)
    L=zeros(K,length(B),5)
    L[b,:]=E
    _,G=factorize!(deepcopy(B))
    Z=solve!(copy(L),G)
    @test testsolve(B,Z,L)
    full=project(R,J,Z,zero(R.X))
    @test val.(full)==transpose(L)*Z
    @test iszero(slope.(full))
    # Independent derivative check. Length dilation doubles precisely
    # the Hessian entries that contain area rather than spin variations.
    Z0=copy(Z)
    for u in values(J.spin)
        u==0 || (Z0[u,:].=K(0))
    end
    T=zeros(K,5,5)
    for j in eachindex(B),(k,x) in B[j]
        T.+=x*Z0[j,:]*transpose(Z0[k,:])
    end
    @test slope.(project(R,J,Z,R.X))==2T
    @test iszero(slope.(project(R,J,Z,ones(K,size(R.X)))))
    dirs=[(i,a) for i in (4,7,8,9) for a in 1:4]
    @test isdisjoint(first.(dirs),D.parent)
    cols=Vector{K}[]
    joint=zero(R.X)
    for (l,(i,a)) in pairs(dirs)
        v=zero(R.X)
        v[a,i]=K(1)
        joint[a,i]=K(l)
        T1=-slope.(project(R,J,Z,v;reverse_order=alt))
        @test T1==transpose(T1)
        push!(cols,[T1[j,k] for j in 1:5 for k in j:5])
    end
    M=hcat(cols...)
    fullsum=-slope.(project(R,J,Z,joint;reverse_order=!alt))
    @test [fullsum[j,k] for j in 1:5 for k in j:5]==M*K.(1:16)
    d,U=fieldsolve(M[:,1:15],Matrix{K}(I,15,15))
    @test d==K(186259,915211)
    @test M[:,1:15]*U==I
    println("gauge ",alt," geometry minor ",d)
    M
end
@testset "Exterior geometry controls the entire symmetric feedback at fixed parent" begin
    @test ranktest(false)==ranktest(true)
end
end

# Lemma S9.5. One local split with exact Lorentzian lengths.
# Use a separate module so the rational calculation cannot use the modular field.
module LocalSplit
using Test, LinearAlgebra
const Rat = Rational{BigInt}

function signed_minors(x::Rat)
    e, t = x / 64, Rat(1) / 1024
    p = Rat[0, 0, 0, 0]
    q = Rat[-1, 1, 2, t]
    i, j, k = Rat[1, 0, 0, 0], Rat[0, 1, 0, 0], Rat[0, 0, 1, 0]
    s = 2 + 5 * e / 2
    w = (k + e * (q + 2 * i + j / 2)) / s
    points = [p, q, i, j, k, w]
    function length2(a, b, delta)
        v = points[a] - points[b]
        dot(v, v) - 2 * v[4]^2 + (minmax(a, b) == (1, 2) ? delta : zero(Rat))
    end
    function minor(vertices, side, order)
        root = first(vertices)
        legs = vertices[2:order+1]
        d(a, b) = length2(a, b, side * 8 * e * t^2)
        g = [(d(a, root) + d(b, root) - d(a, b)) / 2 for a in legs, b in legs]
        # The row and column for W each carry one denominator s.
        det(g) * (6 in legs ? s^2 : one(Rat))
    end
    results = Rat[]
    for omitted in 3:5
        cell = setdiff(1:6, [omitted])
        push!(results, -minor(cell, 0, 4))
        for side in (-1, 1)
            crosses = (omitted == 3 && side == 1) || (omitted == 4 && side == -1)
            push!(results, (crosses ? 1 : -1) * minor(cell, side, 4))
            for vertex in cell
                port = setdiff(cell, [vertex])
                for order in 1:3
                    push!(results, minor(port, side, order))
                end
            end
        end
    end
    results
end

@testset "Exact local split on the full positive parameter interval" begin
    nodes = Rat.(0:8) ./ 8
    basis = [binomial(8, k) * x^k * (1-x)^(8-k) for x in nodes, k in 0:8]
    values = Matrix(transpose(hcat(signed_minors.(nodes)...)))
    coefficients = basis \ values
    @test size(coefficients) == (9, 99)
    @test basis * coefficients == values
    @test all(>=(0), coefficients)
    @test all(>(0), coefficients[end, :])
    @test count(iszero, coefficients) == 28
end
end
