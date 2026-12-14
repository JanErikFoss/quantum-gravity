using LinearAlgebra, DelimitedFiles, Test
BLAS.set_num_threads(1)
length(ARGS) <= 2 || error("Expected optional reference and wider-rule directories")
function loadmap(name, dir=joinpath(@__DIR__, "..", "data"))
    rows=readdlm(joinpath(dir, name * ".tsv"),'\t',Float64)
    n=size(rows,2)÷2
    complex.(rows[:,1:n],rows[:,n+1:end])
end
names = ("coarse", "middle", "final", "tangent")
reference = loadmap.(names)
C, M, F, V = isempty(ARGS) ? reference : loadmap.(names, Ref(ARGS[1]))
for (name, original, rebuilt) in zip(names, reference, (C,M,F,V))
    println(name, " reference deviation ", norm(original - rebuilt))
    @test norm(original - rebuilt) < 1e-10
end

# Columns enumerate the six input tetrahedra with the first changing fastest.
# The unchanged simplex (1,2,6,8,10) touches input positions 1, 2 and 5.
function local_input(A)
    tensor = reshape(A, 64, 2, 2, 2, 2, 2, 2)
    reshape(permutedims(tensor, (1,4,5,7,2,3,6)), :, 8)
end
for (name, X, expected) in (("local joint", [local_input(C); local_input(M)], 5),
                            ("local final", local_input(F), 8),
                            ("joint", [C; M], 40))
    spectrum = svdvals(X)
    println(name, " singular values ", spectrum)
    for tol in (1e-8, 1e-10, 1e-12)
        @test count(>(tol * first(spectrum)), spectrum) == expected
    end
end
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
    println("Singular values ", label, " ", svdvals(c), " ", svdvals(m), " ", svdvals(f))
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
    # This older witness depends on the arbitrary phase of two singular vectors.
    # Only the orthogonal construction below is a phase-independent regression.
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
    for block in (c, A)
        x, y = eachcol(block * Vpair)
        @test norm(x*x' - y*y') < 1e-12
    end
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
    # Pin the reference preparation, including the tangent basis, across rules.
    if length(ARGS) == 2
        wider = loadmap.(names, Ref(ARGS[2]))
        for (name, X, Y) in zip(names, (C,M,F,V), wider)
            println(name, " wider-rule operator change ", opnorm(X - Y))
            @test opnorm(X - Y) < 1e-5
        end
        dc = pairdist(wider[1]*V, z, w)
        df = pairdist(wider[3]*V, z, w)
        println("Fixed pair, wider rule: ", dc, " ", df)
        @test dc < 1e-5 && df > 0.99999
    end
    for H in (C',M',F')
        @test lost(H*f,Z)==2
        println("Cap ranks ",ranks(H*c)," ",ranks(H*f)," missing ",lost(H*f,Z))
    end
end
