using LinearAlgebra, Test
@testset "Gram and horizontal spinor lifts" begin
    σ=([0 1;1 0],[0 -im;im 0],[1 0;0 -1])
    for t in 1:12
        rays=[normalize(ComplexF64[1+j*im, t+j^2-im]) for j in 1:4]
        N=hcat(([real(dot(z,p*z)) for p in σ] for z in rays)...)
        @test rank(N)==3
        W=reshape(sin.(t .+ (1:12)),3,4)
        W-=N*Diagonal(diag(N'*W))
        G=N'*W+W'*N
        L=pinv(N')
        V=L*G*(I-N'*L/2)
        @test norm(N'*V+V'*N-G)<1e-10
        Ω=(W-V)*pinv(N)
        @test norm(Ω+Ω')<1e-8
        @test norm(W-V-Ω*N)<1e-9
        for (j,z) in enumerate(rays)
            h=sum(V[k,j]*σ[k] for k in 1:3)*z/2
            @test abs(dot(z,h))<1e-10
            @test norm([2real(dot(h,p*z)) for p in σ]-V[:,j])<1e-10
        end
    end
end
@testset "Archived boundary comparisons" begin
    file=joinpath(@__DIR__,"..","..","..","..","papers","directional-curvature-response","supplement","data","MOVING_NORMALS.txt")
    rows=Dict{Tuple{String,String},Float64}()
    for s in readlines(isempty(ARGS) ? file : ARGS[1])
        m=match(r"key = (\([^)]+\)), name = :(\w+), err = ([^,]+)",s)
        isnothing(m) && continue
        rows[(m[1],m[2])]=parse(Float64,m[3])
    end
    ids=unique(first.(collect(keys(rows))))
    @test length(ids)==8
    for k in ids
        @test 611<rows[k,"fixed"]<671
        @test 0<rows[k,"moving"]<1.3e-9
        @test 0<rows[k,"rotated"]<1.3e-9
    end
    for (s,y) in zip((0.5,0.9,0.99),(167.54,6.70,0.0670))
        @test rows["(0.0, -1.0)","fixed"]*(1-s)^2≈y rtol=0.0003
    end
end
