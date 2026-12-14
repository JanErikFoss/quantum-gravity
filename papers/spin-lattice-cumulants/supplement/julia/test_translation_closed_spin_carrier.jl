using Test, LinearAlgebra
include("audit_translation_closed_spin_carrier.jl")

@testset "Complete integer orbit and Fourier readout" begin
    P=antiperiodic_carrier(8)
    @test circshift(P.F,(1,0))==P.F*P.shift
    @test P.shift^4==-I
    @test P.shift^8==I
    V=primitive_closed_carrier(12)
    @test V.shift^6==-I && circshift(V.F,(1,0))==V.F*V.shift
    Q=flux_integer_profile(8)
    @test general_carrier_bloch_chart(1,Q.F,77,4)≈boundary_bloch_chart(1,Q,77,4) atol=1e-16
    @test general_carrier_bloch_chart(3,Q.F,77,4)≈boundary_bloch_chart(3,Q,77,4) atol=1e-16
end

@testset "The cap spin constraints are translated with the carrier" begin
    T=continuum_fem_setup()
    for cells in (8,12)
        n=cells÷2; P=primitive_closed_carrier(cells)
        cap=bloch_cap_area(T,[0.,0.,pi],n)
        S=cap_multiband_support(cap,P.F,Matrix{Int}(I,12,12),3,101;groups=((1,2,3,4),),keep_incidence=true)
        R=kron(P.shift,Matrix{Int}(I,12,12))
        check=translation_support_audit(S,R)
        @test check.walls
        @test check.parity
    end
end

@testset "Translation removes the alias, not the momentum-balanced quartic" begin
    P=antiperiodic_carrier(8)
    A=Matrix{ComplexF64}(I,4,4)*(1.7+.2im)
    d=cispi.(collect(0:3)/4)/2
    M=Matrix{Int}(I,4,4); S=(;B=M,facets=(;rows=vcat(M,-M),offset=fill(1.5,8)))
    same=conditioned_tensor_fourth((;A,drive=hcat(d,zero(d),d,zero(d))),S;energy=60.)
    bal=conditioned_tensor_fourth((;A,drive=hcat(d,zero(d),conj(d),zero(d))),S;energy=60.)
    w=exp(-A[1]/2); k=2w/(1+2w)
    @test same.accepted==bal.accepted==81
    @test norm(same.mixed_matrix)<1e-14
    @test bal.mixed_matrix[1,1]≈(k-3k^2)/4 atol=1e-14
end

@testset "Reciprocal lattice connected fourth derivative" begin
    z=(;A=reshape(ComplexF64[1.1+.35im],1,1),drive=ComplexF64[1 .2im .4+.1im -.8])
    S=(;B=fill(2,1,1),facets=(;rows=zeros(Int,0,1),offset=Float64[]))
    a=conditioned_tensor_fourth(z,S;energy=120.)
    q=reciprocal_tensor_problem(z,S)
    b=conditioned_tensor_fourth(q.dual,q.lattice;energy=120.)
    @test a.complete && b.complete
    @test a.mixed_matrix≈b.mixed_matrix atol=1e-13
    @test maximum(a.connected_fourth)>a.bound+b.bound
end
