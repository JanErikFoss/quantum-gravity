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

# Proposition S9.4. Each column must use its own leading intensity.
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
@testset "Complete exterior Gram, packet normalization and orientation separation" begin
    check()
    symbol_normalization()
    packets()
end
end