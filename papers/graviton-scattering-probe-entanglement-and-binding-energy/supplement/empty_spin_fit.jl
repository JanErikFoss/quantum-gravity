module EmptySpinFit

using LinearAlgebra, Test

export empty_gram, certified_weight

"""
    empty_gram(V, empty, gate)

V has one row per observed exit and columns in a real polynomial basis.
The gate is between zero and one. Keep the original empty division.
Use rational entries for exact certificate checks.
"""
function empty_gram(V::AbstractMatrix{<:Real}, empty::AbstractVector{<:Real},
                    gate::AbstractVector{<:Real})
    size(V,1) == length(empty) == length(gate) || throw(DimensionMismatch("exit rows"))
    all(isfinite,V) && all(x -> isfinite(x) && x >= 0, empty) &&
        all(x -> 0 <= x <= 1, gate) || throw(ArgumentError("invalid empty weights or rows"))
    mass = sum(empty)
    isfinite(mass) && mass > 0 || throw(ArgumentError("empty division"))
    V' * Diagonal((gate .* empty) ./ mass) * V
end

"""
    certified_weight(V, empty, gate, N, origin, c, d, delta, limit)

Check the two linear-program certificates in Appendix AB and return
multipliers for the raw rows of calibrated_return. N contains real
evaluation functionals on the known polynomial domain. origin evaluates
the same basis at zero. The user supplies a feasible (c,d), including
any exact correction for a numerical residual. The check does not
certify the geometric domain or the norming property of N.
"""
function certified_weight(V,empty,gate,N,origin,c,d,delta,limit)
    G = empty_gram(V,empty,gate)
    size(N) == (length(d),length(c)) && length(origin) == size(V,2) == length(c) ||
        throw(DimensionMismatch("certificate"))
    all(x -> x isa Rational{BigInt} && isfinite(x), (delta,limit)) && delta >= 0 && limit >= 0 ||
        throw(ArgumentError("invalid tolerances"))
    for a in (V,empty,gate,N,origin,c,d)
        eltype(a) <: Rational{BigInt} || throw(ArgumentError("use exact Rational{BigInt} data"))
    end
    norm1 = sum(abs,d)
    norm1 <= delta && all(x -> abs(x) <= limit,N*c) ||
        throw(ArgumentError("certificate budget"))
    G*c + N'*d == origin || throw(ArgumentError("reproduction identity"))
    gate .* (V*c)
end

const Q = Rational{BigInt}

@testset "Empty count polynomial recovery" begin
    # Monomials 1,x,x². All empty mass on the gate is at ±a.
    # G is singular, so exact reproduction at the origin is impossible.
    # The signed residual uses three point evaluations on [-1,1].
    for j in 4:22
        a = Q(1,2^j)
        xs = Q[-a, a, 0, 1]
        V = hcat(one.(xs),xs,xs.^2)
        gate = Q[1,1,1,0]
        empty = Q[1,1,0,2]
        G = empty_gram(V,empty,gate)
        N = Q[1 -1 1; 1 0 0; 1 1 1]
        origin = Q[1,0,0]
        c = Q[2,0,0]
        d = Q[-a^2/2,a^2,-a^2/2]
        delta = 2a^2
        @test G*Q[-a^2,0,1] == zeros(Q,3)
        @test dot(origin,Q[-a^2,0,1]) != 0
        w = certified_weight(V,empty,gate,N,origin,c,d,delta,Q(2))
        @test w == Q[2,2,2,0] # Keep zero-empty rows.
        @test dot(empty,w) == sum(empty)
        for f in (Q[1,2,-3], Q[-4,7,9], Q[2,0,0])
            residual = dot(w .* empty,V*f)/sum(empty) - f[1]
            @test residual == -dot(d,N*f)
            @test abs(residual) <= delta*maximum(abs,N*f)
        end
        @test_throws ArgumentError certified_weight(V,empty,gate,N,origin,c,d,delta/2,Q(2))
        @test_throws ArgumentError certified_weight(V,empty,gate,N,origin,c,d,delta,Q(1))
        @test_throws ArgumentError certified_weight(V,empty,gate,N,origin,c,-d,delta,Q(2))
        @test_throws ArgumentError empty_gram(V,empty,Q[1,1,-1,0])
    end
    # Changing the empty weights changes the fit, but leaves the constant exact.
    V = Q[1 1; 1 2]
    o = Q[1,0]
    for n in 1:11
        m = Q[1,n]
        c = empty_gram(V,m,ones(Q,2)) \ o
        w = certified_weight(V,m,ones(Q,2),V,o,c,zeros(Q,2),Q(0),Q(30))
        @test w .* m / sum(m) == Q[2,-1]
    end
    # For beta densities f(x) proportional to x^k(1-x)^l, the score
    # S=1+x ∂log f satisfies E S²=-E[x∂S]. Check higher powers by moments.
    for k in 1:4, l in 10:13, m in 1:4
        moment(j) = prod(Q(k+i,l-i+1) for i in 1:j;init=one(Q))
        mixed(b,j) = sum(binomial(b,i)*big(k+1)^(b-i)*big(-l)^i*moment(i+j) for i in 0:b)
        @test mixed(2m,0) == (2m-1)*l*(mixed(2m-2,1)+mixed(2m-2,2))
    end
    @test 85*45//4 < 960
    @test 405-499//100*281+961+28//3 < 0
    @test 405-499//100*86+28//3 < 0
    @test -420+406+28//3 < 0
    @test 960-1500 < -420
    @test 2*960+420 < 2341
    @test 2341+406-3000+28//3 < 0
    @test 2341-2500+28//3 < 0
    @test maximum((4*80+4*160,231+2*80+4*160,462+4*160,801+80+3*160)) < 1400
end
end
