include("test_moving_boundary.jl")
function joint66(s,g,P;bulk=false)
    m=length(P.areas)
    k=P.gamma/2
    n=size(g.B,2)
    b=m-24
    F=im/k*s.E
    if bulk
        # Linear independent bulk area shifts, fixed exterior metric.
        Y=zeros(m+96,19+96+b)
        Y[b+1:m,1:19]=g.B[b+1:m,1:19]
        Y[m+1:end,20:115]=I(96)
        Y[1:b,116:end]=I(b)
        # Exterior angles are the only nonzero chain term with affine bulk coordinates.
        # Only used at flat geometry where all residual angles vanish.
        @assert norm(g.phi)<1e-10
        return schur66(transpose(Y)*F*Y,115)
    end
    Y=zeros(m+96,n+96)
    Y[1:m,1:19]=g.B[:,1:19]
    Y[m+1:end,20:115]=I(96)
    n==20 && (Y[1:m,end]=g.B[:,end])
    M=transpose(Y)*F*Y
    ix=[1:19;116:size(Y,2)]
    M[ix,ix]+=g.area2
    n==20 ? schur66(M,115) : M
end
function structure66(flat,curve,geo,saved)
    @testset "Independent coherent ray variations" begin
        for key in sort(collect(keys(saved)))
            u,v=key
            data=v==-1 ? flat[u] : curve[v]
            a,b=saved[key].stages
            r=geo[key]
            R=a.R
            T=[Matrix{Float64}(I,19,19);R]
            scale=norm(saved[key].target)
            for bulk in (false,true)
                bulk && key!=(0.,0.) && continue
                Δ=joint66(b,r.c,data.charts[2][1];bulk)-joint66(a,r.a,data.charts[1][1];bulk)
                actual=transpose(T)*Δ*T
                diff=actual-saved[key].target
                cross=Δ[20:end,:]*T
                Q=Δ[20:end,20:end]
                model=[I(19) zeros(19,96);-R I(96)]
                pred=model'*[saved[key].target zeros(19,96);zeros(96,19) Q]*model
                sv=svdvals(diff)
                println("JOINT ",(;key,bulk,err=norm(diff)/scale,mixed=norm(cross)/scale,
                    factor=norm(Δ-pred)/scale,rank=count(>(1e-7*scale),sv),s=sv[1:3]./scale))
                if !bulk
                    @test norm(cross)<1e-8*scale
                    @test norm(Δ-pred)<1e-8*scale
                    @test norm(actual-(schur66(b.moving)-a.moving))<1e-7*scale
                else
                    w=normalize(geo[key].rankone[:,argmax(diag(abs.(geo[key].rankone)))])
                    @test norm(actual-actual*w*w')<1e-8*scale
                    @test norm(diff)>1e-4*scale
                    println("BULK ",(;coef=dot(saved[key].target,actual)/scale^2,offaxis=norm(actual-actual*w*w')/scale))
                end
            end
        end
    end
end
if abspath(PROGRAM_FILE) == @__FILE__
    structure66(deserialize.(ARGS)...)
end
