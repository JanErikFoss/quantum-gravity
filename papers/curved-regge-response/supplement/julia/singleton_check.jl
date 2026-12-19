module Singleton
using Test,LinearAlgebra
"--local-only" in ARGS || include("edge_dependence_check.jl")
include("shape_blocks.jl")
bracket(a,b)=a*b-b*a
g(a,b)=tr(a*b)/2
function singleton(F,p,q,i,τ)
    j,k=setdiff(F.parent,[p,q,i])
    o=F.o
    d=facet(p,q,j,k)
    cell=last(F.ports[d])
    function data(t)
        faces=facets(t)
        l=findfirst(==(t),facets(F.cells[cell]))
        s=[F.sign[cell]*F.flip[f]*(-1)^(l+a) for (a,f) in pairs(faces)]
        U=[F.U[f] for f in faces]
        A=[F.A[f] for f in faces]
        n=[s[b]*A[b]*(2F.P[f]-SH.I2) for (b,f) in pairs(faces)]
        @test iszero(sum(n))
        a=findfirst(f->k ∉ f,faces)
        b=findfirst(f->j ∉ f,faces)
        (;faces,s,U,A,n,a,b)
    end
    D=data(d)
    u,v=D.n[D.a],D.n[D.b]
    function decompose(t,w)
        (;s,U,A,n,a,b)=data(t)
        @test n[a]==w*u && n[b]==w*v
        x=[l==a ? w*bracket(u,v) : l==b ? -w*bracket(u,v) : zeros(K,2,2) for l=1:4]
        function pure(h)
            M=[U[l]*SH.sigma[h*s[l]==1 ? 2 : 3]*inv2(U[l]) for l=1:4]
            C=hcat(vec.(M)...)
            ix=pivotcolumns(transpose(C))
            _,r=fieldsolve(C[ix,1:3],-C[ix,4:4])
            P=[c*z for (c,z) in zip([r[:];1],M)]
            @test iszero(sum(P))
            P
        end
        y,z=pure(1),pure(-1)
        flat(v)=reduce(vcat,vec.(v))
        Q=hcat(flat(y),flat(z),[flat([bracket(r,z) for z in n]) for r in SH.sigma]...)
        ix=pivotcolumns(transpose(Q))
        _,r=fieldsolve(Q[ix,:],reshape(flat(x)[ix],:,1))
        @test vec(Q*r)==flat(x)
        plus=[r[1]*z for z in y]
        minus=[r[2]*p for p in z]
        h(V)=g(u,V[b])+g(v,V[a])
        @test h(plus)==-h(minus)
        h(plus),plus,minus
    end
    c0,y0,z0=decompose(d,K(1))
    c1=first(decompose(facet(o,p,j,k),-τ))
    c2=first(decompose(facet(o,q,j,k),τ-1))
    e,l=K[],K[]
    for (m,f) in pairs(D.faces)
        H=F.V[f]*F.H[d]*F.U[f]
        h=H[2,2]/H[1,1]
        U=D.U[m]
        y1=inv2(U)*y0[m]*U
        z1=inv2(U)*z0[m]*U
        if D.s[m]==1
            push!(e,y1[1,2]/(2D.A[m]*h))
            push!(l,z1[2,1]*h/2)
        else
            push!(e,y1[2,1]/(2D.A[m]))
            push!(l,z1[1,2]/2)
        end
    end
    (c0+c1+c2)/c0,e,l
end

function compare()
    D,Eall,G,S0=polar_data()
    n=0
    for p in D.parent,q in D.parent
        p<q || continue
        off=setdiff(D.parent,[p,q])
        rows=findall(x->x in off,D.parent)
        E=Eall[:,rows]
        a=pivotcolumns(transpose(E))
        _,T=fieldsolve(transpose(E[a,:]),Matrix{K}(I,3,3))
        for (h,i) in pairs(off)
            base=nothing
            for (num,den,t) in [(3,5,7),(4,7,1),(1,4,9),(-1,2,7),(3,2,9)]
                τ=K(num)/K(den)
                F=edgecase(D,p,q,τ,i)
                # Keep the signed plane and CP basis, restore the positive
                # area convention on extensions of the old edge.
                if num<0 || num>den
                    for k in off
                        f=facet(num<0 ? p : q,k,F.o)
                        F.A[f]=-F.A[f]
                        F.flip[f]=-F.flip[f]
                    end
                end
                α,e,l=singleton(F,p,q,i,τ)
                if isnothing(base)
                    base=(e,l)
                else
                    @test (e,l)==base
                end
                Z=chart(F)
                w=private_indices(F,Z)
                _,_,S1=reduce_private(matrix(assemble(F,Z),K(t)),w)
                M=transpose(T)*(S0-S1)[a,a]*T
                @test E*M*transpose(E)==S0-S1
                # Log Hessian gives the negative of D and g in R1494.
                ix=4(rows[h]-1).+(1:4)
                y=G[4 .* rows .- 3,ix]*l
                y[h]-=α*e[1]
                target=zeros(K,3)
                target[h]=transpose(l)*e/e[1]
                @test !iszero(target[h])
                @test M*y==target
                n+=1
            end
        end
    end
    @test n==150
end
@testset "Scalar on the isolated tetrahedron of each line" compare()
end