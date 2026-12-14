using LinearAlgebra, DelimitedFiles, Test
BLAS.set_num_threads(1)
function loadmap(name)
    rows=readdlm(joinpath(@__DIR__,"..","data",name*".tsv"),'\t',Float64)
    n=size(rows,2)÷2
    complex.(rows[:,1:n],rows[:,n+1:end])
end
C,M,F,V=loadmap.(("coarse","middle","final","tangent"))
@test size(C)==size(M)==size(F)==(64,64)
@test size(V)==(64,7) && norm(V'V-I)<1e-12
@test all(A->abs(norm(A)-1)<1e-12,(C,M,F))
for (label,B) in (("tangent",V),("full",Matrix{ComplexF64}(I,64,64)))
    c,m,f=C*B,M*B,F*B
    ranks(A)=Tuple(rank(A;rtol=t) for t in (1e-8,1e-10,1e-12))
    Z=nullspace(c;rtol=1e-10)
    Y=nullspace([c;m];rtol=1e-10)
    lost(A,Z)=count(>(opnorm(A)*1e-10),svdvals(A*Z))
    println(label," ranks ",ranks(c)," ",ranks(m)," ",ranks(f))
    println("Hidden final ranks ",lost(f,Z)," ",lost(f,Y))
    println("Relative Frobenius loss ",norm(f*Z)/norm(f),", op loss ",opnorm(f*Z)/opnorm(f))
    println("Final relative minimum ",minimum(svdvals(f))/opnorm(f))
    if label=="full"
        @test lost(f,Z)==59 && lost(f,Y)==24
        @test ranks(c)==(5,5,5) && ranks(m)==(40,40,40) && ranks(f)==(64,64,64)
        continue
    end
    @test ranks(c)==(5,5,5) && ranks(m)==ranks(f)==(7,7,7)
    @test lost(f,Z)==2 && lost(f,Y)==0
    @test norm(c*Z)<1e-12
    e=svd(c;full=true)
    println("Spectrum of coarse restriction ",e.S)
    println("Spectrum of final restriction ",svdvals(f))
    u=e.V[:,1];v=Z*svd(f*Z).V[:,1]
    function pairdist(T,u,v)
        a,b=T*(u+v),T*(u-v)
        norm(a*a'/norm(a)^2-b*b'/norm(b)^2)/sqrt(2)
    end
    @test pairdist(c,u,v)<1e-12
    println("Reference SVD phase distance ",pairdist(f,u,v))
    @test pairdist(f,u,v)>0.98
    S=svd(m*Z)
    A=S.U[:,1:2]'*m
    @test only(unique(ranks([c;A[1:1,:]])))==6
    E=[c;A]
    @test only(unique(ranks(E)))==7
    D=f*pinv(E;rtol=1e-10)
    @test norm(D*E-f)/norm(f)<1e-11
    p=(svdvals(D)[7]/opnorm(D))^2
    @test abs(p-8.1702876614e-5)<1e-12
    println("Worst success on normalized encoded rays ",p)
    # Impose z perpendicular to v in both the input metric and the final Gram,
    # with the auxiliary component of z exactly zero. Choose the brightest such z.
    W=nullspace([A;v';(f*v)'*f];rtol=1e-10)
    println("Target norm ",norm(f*v)," range ",svdvals(f*W))
    z=W*svd(c*W).V[:,1]
    w=norm(f*z)/norm(f*v)*v
    Vpair=hcat(z+w,z-w)/hypot(norm(z),norm(w))
    @test all(x->abs(norm(x)-1)<1e-12,eachcol(Vpair))
    @test norm(A*z)<1e-12 && norm(c*w)<1e-12
    @test norm(c*Vpair[:,1]-c*Vpair[:,2])<1e-12
    @test minimum(norm.(eachcol(c*Vpair)))>1e-3
    @test norm(A*Vpair[:,1]+A*Vpair[:,2])<1e-12
    @test abs(dot(f*Vpair[:,1],f*Vpair[:,2]))<1e-13
    @test abs(pairdist(f,z,w)-1)<1e-12
    @test pairdist(c,z,w)<1e-12
    println("Orthogonal witness ",pairdist(f,z,w)," coarse distance ",pairdist(c,z,w))
    println("Squared norms on each input: ",[norm(T*Vpair[:,1])^2 for T in (c,A,f)])
    # Conditional robustness for a deterministic coarse-only decoder.
    cmin, fmin = (minimum(norm.(eachcol(t*Vpair))) for t in (c, f))
    @test cmin > 0.146 && fmin > 0.120
    gap = pairdist(f,z,w) - pairdist(c,z,w)
    floor_at_eta = gap/2 - 1e-3*(inv(cmin) + inv(fmin))
    @test floor_at_eta > 0.484
    println("Trace error lower bound at operator perturbation 0.001 ", floor_at_eta)
    for H in (C',M',F')
        @test lost(H*f,Z)==2
        println("Cap ranks ",ranks(H*c)," ",ranks(H*f)," missing ",lost(H*f,Z))
    end
end
