module WeakSpokeCheck
using Test, LinearAlgebra
include("shared_vertex_check.jl")
const SV=SharedVertex
const Q=SV.Q
const G=SV.G
const V=SV.V
const pair=SV.pair

# The normal of each fixed triple. Normalization is absorbed in
# the unknown excess. All rows in the comparison are rational.
function pin(l)
    B=G*V[:,SV.rest(l)]
    Q[(-1)^k*det(B[SV.rest(k),:]) for k in 1:4]
end
wedge(u,v)=u*v'-v*u'

# Unknowns D, four normal excesses and four weighted unit-lift
# variations. The latter include derivatives of the radial scale.
function source(j,sign,reflection,hold)
    E=Matrix{Q}(I,24,24)
    D=E[1:4,:]
    Z(l)=E[4l+5:4l+8,:]
    Y=sign*V[:,j]  # use the ray rather than its unit multiple
    O=pin(j)
    Y0=reflection ? Y-2*O*(pair(Y,O)/pair(O,O)) : Y
    rows=Vector{Q}[]
    for l in 1:4
        U = D-pin(l)*E[4+l,:]'
        active = SV.rest(l)
        # Derivative of W_j is zero. Across the other port use
        # the transported vector Z(l) for the two active sources.
        for i in active, k in active
            i<k || continue
            for a in 1:24
                Wi = i==j ? zeros(Q,4,4) : wedge(Z(l)[:,a],V[:,i])
                Wk = k==j ? zeros(Q,4,4) : wedge(Z(l)[:,a],V[:,k])
                W = Wk-Wi-wedge(U[:,a],V[:,k]-V[:,i])
                if a==1
                    append!(rows,[zeros(Q,24) for _ in 1:6])
                end
                q=length(rows)-6
                for p in 1:4, r in p+1:4
                    q+=1
                    rows[q][a]=W[p,r]
                end
            end
        end
        if l!=j
            for i in SV.rest(j,l)
                push!(rows,(Z(l)-Z(j))'*G*V[:,i])
            end
            push!(rows,Z(l)'*G*Y-Z(j)'*G*Y0)
        end
    end
    if hold!=0
        v=V[:,hold]
        push!(rows,Z(j)'*G*(pair(v,v)*Y0-pair(v,Y0)*v))
    end
    reduce(vcat,transpose.(rows))
end

@testset "A single held scale kills the transported source kernel" begin
    for j in 1:4
        @test pair(pin(j),pin(j)) < 0
        for s in (-1,1), ref in (false,true)
            @test SV.rank_exact(source(j,s,ref,0)) == 23
            for i in SV.rest(j)
                @test SV.rank_exact(source(j,s,ref,i)) == 24
            end
        end
    end
end

@testset "Rectangular widths and counting two independent grids" begin
    for j in 2:10, i in 0:j
        J,N = big(2)^(4j),big(2)^(2j+2i)
        B=N//isqrt(J)
        @test 2//N <= 2/B
        @test B/isqrt(N) <= 1
        @test N^15//isqrt(N)^23/B^3 == isqrt(J)^3*isqrt(N)
        @test N^15//isqrt(N)^24/B^2 <= isqrt(J)^3*isqrt(N)
        # A single high-width strip centered between parity sites.
        # Thicken the accepted sites by half their spacing on each side.
        for a in (-3//7,0//1,1//2), parity in 0:1
            left = ceil(BigInt, (N*(a-1/B)-parity)/2)
            right = floor(BigInt, (N*(a+1/B)-parity)/2)
            @test right >= left
            @test (2left+parity-1)//N >= a-1/B-1//N
            @test (2right+parity+1)//N <= a+1/B+1//N
            @test 2*(right-left+1)//N <= 2/B+2//N
        end
    end
end
end
