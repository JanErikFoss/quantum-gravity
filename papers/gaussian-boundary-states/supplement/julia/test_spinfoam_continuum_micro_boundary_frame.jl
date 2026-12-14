using Test
include("spinfoam_continuum_micro_boundary_frame.jl")

@testset "Coherent phase span and microscopic covariance" begin
    q=reshape(ComplexF64[1,0],2,1)
    real_only=cap_micro_frame_test(q,q)
    @test real_only.worst≈exp(.25)-1
    conjugate=cap_micro_frame_test(q,im*q)
    @test conjugate.worst<1e-14 && conjugate.min_symplectic≈1
    a=.3
    oblique=cap_micro_frame_test(q,reshape(ComplexF64[im*a,sqrt(1-a^2)],2,1))
    @test oblique.worst≈expm1((1-a^2)/4)
    p0=ComplexF64[im*a,sqrt(1-a^2)]
    s,t=vec(q)/2,-vec(q)/2
    overlap(x,y)=exp(-(sum(abs2,x)+sum(abs2,y))/2+dot(x,y))
    gh=cap_nonlinear_hermite(16)
    composed=sum(gh.weight[i]*gh.weight[j]*begin
        w=vec(q)*gh.nodes[i]+p0*gh.nodes[j]
        exp(sum(abs2,w))*overlap(s,w)*overlap(w,t)
    end for i in eachindex(gh.nodes),j in eachindex(gh.nodes))
    @test abs(composed/overlap(s,t)-(1+oblique.worst))<1e-13
    d=cap_micro_decode(q,reshape(ComplexF64[im*a,sqrt(1-a^2)],2,1))
    @test d.valid && d.environment≈sqrt(1-a^2)/a
    @test d.reduced_frame<1e-14
    @test cap_micro_shape_room(q,reshape(p0,2,1),reshape(ComplexF64[0.,1.],2,1)).worst<1e-14
    seed=cap_micro_squeezed_seed(q,reshape(p0,2,1))
    @test seed.valid && seed.purity<1e-12 && seed.repaired<1e-13
    @test seed.max_squeeze>0 && seed.log_reference_fidelity<0
    trivial=cap_micro_squeezed_seed(q,im*q)
    @test abs(trivial.max_squeeze)<1e-13 && trivial.repaired<1e-13
    common=cap_micro_common_seed_test(q,im*q,reshape(ComplexF64[1,1],2,1),
                                      reshape(ComplexF64[im,-.5im],2,1))
    @test common.valid && common.spectrum.maximum≈2 && common.violation≈1
    @test cap_micro_common_seed_test(q,im*q,q,im*q).violation<1e-14

    # Recover the same independent coherent reference from the common
    # normalized Hilbert metric. Ordering is 1 spin, then x/x/y/y.
    A=Matrix(Diagonal(ComplexF64[-.5,-1,-1,-1,-1]))
    x=reshape([2.,0.,0.,0.,0.],5,1)
    p=reshape(ComplexF64[im,0,0,0,0],5,1)
    f=cap_micro_conditional_frame(A,x,p;spins=1)
    @test f.valid && f.frame.worst<1e-14
    y=reshape([0.,1.,0.,0.,0.],5,1)
    z=reshape(ComplexF64[0,im,0,1,0],5,1)
    v=cap_micro_conditional_frame(A,y,z;spins=1)
    @test v.valid && v.frame.worst<1e-14
end
