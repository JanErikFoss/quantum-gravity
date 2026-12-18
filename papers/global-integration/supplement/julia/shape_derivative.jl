struct Jet <: Number
    v::K
    d::K
end
Jet(v::Union{K,Integer})=Jet(K(v),K(0))
Jet(v::Jet)=v
Base.convert(::Type{Jet},x::Union{K,Integer})=Jet(x)
Base.promote_rule(::Type{Jet},::Type{K})=Jet
Base.promote_rule(::Type{Jet},::Type{T}) where T<:Integer = Jet
Base.:+(x::Jet,y::Jet)=Jet(x.v+y.v,x.d+y.d)
Base.:-(x::Jet,y::Jet)=Jet(x.v-y.v,x.d-y.d)
Base.:-(x::Jet)=Jet(-x.v,-x.d)
Base.:*(x::Jet,y::Jet)=Jet(x.v*y.v,x.v*y.d+x.d*y.v)
Base.inv(x::Jet)=Jet(inv(x.v),-x.d/(x.v*x.v))
Base.:/(x::Jet,y::Jet)=x*inv(y)
val(x::Jet)=x.v
slope(x::Jet)=x.d
function project(R,J,Z,velocity;reverse_order=false)
    X=Jet.(R.X,velocity)
    moving=[i for i in axes(velocity,2) if !iszero(velocity[:,i])]
    points=Dict{NTuple{3,Int},Tuple{Jet,Matrix{Jet},Matrix{Jet}}}()
    n=size(Z,2)
    Q=zeros(Jet,n,n)
    row(i)=i==0 ? zeros(K,n) : Z[i,:]
    function entry(indices,M,u,v)
        sum(H[u,v]*row(k) for (k,H) in zip(indices,M))
    end
    function add(s,x,y)
        for a in 1:n,b in 1:n
            Q[a,b]+=s*x[a]*y[b]
        end
    end
    for d in sort(collect(keys(R.ports)),rev=reverse_order)
        !isempty(moving) && isdisjoint(d,moving) && continue
        H=SH.normal(X,d)
        @assert val.(H)==R.H[d]
        for (l,f) in pairs(facets(d))
            A,U,V=get!(points,f) do
                if !isdisjoint(f,moving)
                    W=SH.plane(X,f)
                    a=R.A[f]
                    A=Jet(a,-det2(W).d/(2a))
                    @assert A*A==-det2(W)
                    B=(SH.I2+W.*(R.flip[f]/A))./2
                    U=hcat(B[:,1],(SH.I2-B)[:,2])
                    ref=R.V[f]*R.H[d]*R.U[f]
                    V=ref*inv2(U)*inv2(H)
                    @assert val.(U)==R.U[f] && val.(V)==R.V[f]
                    (A,U,V)
                else
                    (Jet(R.A[f]),Jet.(R.U[f]),Jet.(R.V[f]))
                end
            end
            G=V*H*U
            @assert iszero(G[1,2]) && iszero(G[2,1])
            h=G[2,2]/G[1,1]
            left=[inv2(U)*M*U for M in SH.sigma]
            right=[V*M*inv2(V) for M in SH.sigma]
            g1,g2=zeros(Jet,n),zeros(Jet,n)
            for i in R.ports[d]
                k=findfirst(==(d),facets(R.cells[i]))
                s=R.sign[i]*R.flip[f]*(-1)^(k+l)
                x,y=J.frame[i,d]
                z,w=row.(J.cp[i,f])
                p,q,r=entry(x,left,2,1),entry(x,left,1,2),entry(x,left,1,1)
                P,B,T=entry(y,right,1,2),entry(y,right,2,1),entry(y,right,1,1)
                add(K(s)/2,row(J.spin[f]),r-T)
                add(s*A/2,z+p/2,q)
                add(-s*A/2,w+P/2,B)
                add(-A*h/2,z+p,w+P)
                s==1 ? (g1=z+p) : (g2=w+P)
            end
            add(A*h,g1,g2)
        end
    end
    if isempty(moving)
        for f in R.boundary
            z=row(J.spin[f])
            add(-K(1)/8,z,z)
        end
    end
    Q+transpose(Q)
end