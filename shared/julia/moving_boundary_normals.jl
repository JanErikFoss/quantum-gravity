include("regge_quadratic_models.jl")
const pauli66=[ComplexF64[0 1;1 0],ComplexF64[0 -im;im 0],ComplexF64[1 0;0 -1]]
dual66(z)=[-conj(z[2]),conj(z[1])]
normal66(z)=[real(dot(z,p*z)) for p in pauli66]
function transport66(P,sh,side;rotation=0.,second=false)
    nf=length(sh.sets[side])
    ne=length(first(values(sh.fs)).dg)
    rays=Dict{Tuple{Int,Int},Vector{ComplexF64}}()
    for g in P.groups,t in g.terms,(s,l) in enumerate((t.left,t.right))
        (l.group==0 && l.ray==0) || continue
        f=g.col-length(P.areas)+nf
        @assert 1<=f<=nf
        rays[(f,s)]=l.origin
    end
    @assert length(rays)==2nf
    R=zeros(4nf,ne)
    dd=zeros(4nf,ne,ne)
    for (tet,face) in sh.fs
        signs=[sh.sets[side][f][1]==tet ? 1 : 2 for f in face.ids]
        legs=[rays[(f,s)] for (f,s) in zip(face.ids,signs)]
        N=hcat([(s==1 ? 1 : -1)*normal66(z) for (s,z) in zip(signs,legs)]...)
        @assert norm(N'*N-face.G)<1e-9 (tet,signs,N'*N,face.G)
        L=pinv(N')
        for j in 1:ne
            D=face.dg[j]
            V=L*D*(I-N'*L/2)
            if rotation!=0
                a,b,c=rotation.*sin.([j+sum(tet),2j+first(tet),j+last(tet)])
                V+=[0 -c b;c 0 -a;-b a 0]*N
            end
            @assert norm(N'*V+V'*N-D)<1e-8
            for (i,(f,s,z)) in enumerate(zip(face.ids,signs,legs))
                w=(s==1 ? 1 : -1)*V[:,i]
                h=dot(dual66(z),sum(w.*pauli66)*z)/2
                r=4(f-1)+2(s-1)+1
                R[r:r+1,j]=[real(h),imag(h)]
            end
        end
        if second
            @assert rotation==0
            for ((i,j),D2) in face.dd
                Di,Dj=face.dg[i],face.dg[j]
                Si,Sj=L*Di*L',L*Dj*L'
                C=L*D2-(Si*L*Dj+Sj*L*Di)/2+(.375*(Si*Sj+Sj*Si)-.5L*D2*L')*N
                for (l,(f,s,z)) in enumerate(zip(face.ids,signs,legs))
                    w=(s==1 ? 1 : -1)*C[:,l]
                    h=dot(dual66(z),sum(w.*pauli66)*z)/2
                    p=4(f-1)+2(s-1)+1
                    dd[p:p+1,i,j]=dd[p:p+1,j,i]=[real(h),imag(h)]
                end
            end
        end
    end
    second ? (R,dd) : R
end
function extended66(P,A;state=nothing)
    n=size(A.X,1)
    m=length(P.areas)
    nf=get(P,:exterior,24)
    X=svd(hcat(real.(A.X),imag.(A.X))).U[:,1:size(A.X,2)]
    M=zeros(BW,n+4nf,n+4nf)
    U=zeros(BW,n+4nf,m)
    x=zeros(BW,n+4nf)
    area=BW.(P.areas)
    gradient=zeros(BW,n+4nf)
    phase=zeros(BW,m)
    if state!==nothing
        x[1:n]=X*state[1:size(X,2)]
        area[1:m-nf].+=state[size(X,2)+1:end]
    end
    for g in P.groups,t in g.terms
        weight=g.col==0 ? BW(g.area) : area[g.col]
        ids=copy(t.ids)
        function extend(l,s)
            (l.group==0 && l.ray==0) || return l
            i=n+4(g.col-m+nf-1)+2(s-1)+1
            append!(ids,[i,i+1])
            # Normalize the boundary spinor, removing its artificial norm phase.
            for j in i:i+1
                M[j,j]+=weight*(s==1 ? im : -im)*P.gamma
            end
            merge(l,(;ray=i,perpendicular=dual66(l.origin)))
        end
        w=(;left=extend(t.left,1),right=extend(t.right,2))
        if state!==nothing
            wide(l)=merge(l,(;origin=BW.(l.origin),perpendicular=BW.(l.perpendicular)))
            w=(;left=wide(w.left),right=wide(w.right))
        end
        value,a,b=analytic_wedge_jet(w,x,WideBridge(P.gamma),ids)
        M[ids,ids].+=weight*b
        gradient[ids].+=weight*a
        g.col==0 || (phase[g.col]+=value)
        g.col==0 || (U[ids,g.col].+=a)
    end
    F=ComplexF64.(M)
    V=ComplexF64.(U)
    H=X'*F[1:n,1:n]*X
    J=X'*hcat(V[1:n,:],F[1:n,n+1:end])
    mixed=V[n+1:end,:]
    if state===nothing
        @assert norm(mixed)<1e-9
    end
    Q=[zeros(ComplexF64,m,m) transpose(mixed);mixed F[n+1:end,n+1:end]]
    E=transpose(J)*(H\J)-Q
    state===nothing && return E
    b=m-nf
    residual=[X'*ComplexF64.(gradient[1:n]);ComplexF64.(phase[1:b])]
    jac=[H J[:,1:b];transpose(J[:,1:b]) zeros(ComplexF64,b,b)]
    (;E,gradient=ComplexF64.(gradient),phase=ComplexF64.(phase),residual,jac)
end
function run66(flat,curve,geo,shapes,out)
    BLAS.set_num_threads(1)
    saved=Dict{Tuple{Float64,Float64},NamedTuple}()
    exchange(F)=F[1:19,end]*transpose(F[1:19,end])/F[end,end]
    for key in sort(collect(keys(geo)))
        u,v=key
        bank=v==-1 ? flat[u] : curve[v]
        reg=geo[key]
        stages=map(1:2) do side
            P,A=bank.charts[side]
            g=side==1 ? reg.a : reg.c
            R=transport66(P,shapes[key],side)
            alt=transport66(P,shapes[key],side;rotation=.3)
            E=extended66(P,A)
            function form(R)
                Y=[g.B;hcat(R,zeros(96,side-1))]
                im/(P.gamma/2)*transpose(Y)*E*Y+g.area2
            end
            moving=form(R)
            fixed=form(zero(R))
            rotated=form(alt)
            println("SIDE ",(;key,side,realerr=norm(real.(moving)-g.H),damp=norm(imag.(moving)),fixed=norm(fixed-g.H),rotation=norm(rotated-moving)))
            (;moving,fixed,rotated,E,R)
        end
        target=reg.c.H[1:19,1:19]-exchange(reg.c.H)-reg.a.H
        for name in (:fixed,:moving,:rotated)
            a,b=map(x->x[name],stages)
            gap=b[1:19,1:19]-exchange(b)-a
            println("GAP ",(;key,name,err=norm(gap-target)/norm(target),damp=norm(imag.(gap))/norm(target)))
        end
        saved[key]=(;stages,target)
        serialize(out,saved)
        flush(stdout)
    end
end
if abspath(PROGRAM_FILE)==@__FILE__
    run66(deserialize.(ARGS[1:4])...,ARGS[5])
end