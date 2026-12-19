module SlideHessian
using LinearAlgebra
using ..SlideField
include("wing_incidence.jl")
using .WingIncidence
export develop, edge_lines, assemble, chart, addterms!, varying
const Face=NTuple{3,Int}
const Port=NTuple{4,Int}
const Cell=NTuple{5,Int}
const Mat=Matrix{K}
const Form=Vector{Pair{Int,K}}
const sigma=[K[1 0;0 -1], K[0 1;0 0], K[0 0;1 0]]
const I2=K[1 0;0 1]
const e=(1,2,3)
traceless(X)=2X-tr(X)*I2
function xyz(x)
    a,b,c,t=x
    [t+c a-ii*b; a+ii*b t-c]
end
minor3(X)=X[1,1]*det2(X[2:3,2:3])-X[1,2]*det2(X[2:3,[1,3]])+X[1,3]*det2(X[2:3,1:2])
function normal(X,d)
    B=hcat([X[:,i]-X[:,d[1]] for i in d[2:end]]...)
    w=[(-1)^i*minor3(B[setdiff(1:4,i),:]) for i=1:4]
    w[4]=-w[4]
    H=xyz(w)
    @assert !iszero(det2(H))
    H
end
function plane(X,f)
    u,v=[xyz(X[:,i]-X[:,f[1]]) for i in f[2:3]]
    W=ii*traceless(adj2(u)*v).*inv(K(2))
    @assert !iszero(det2(W))
    W
end
function orientations(cells,ports)
    sign=zeros(Int,length(cells))
    sign[1]=1
    q=[1]
    for i in q
        for (h,d) in enumerate(facets(cells[i]))
            for j in ports[d]
                i==j && continue
                k=findfirst(==(d),facets(cells[j]))
                s=-sign[i]*(-1)^(h+k)
                if sign[j]==0
                    sign[j]=s
                    push!(q,j)
                end
                @assert sign[j]==s
            end
        end
    end
    @assert all(!iszero,sign)
    sign
end
function develop(;links=1,layers=12,seed=701,edge_limit=false)
    cores,rims,C,central,stars,n=generate(links;layers)
    parent=popfirst!(C)
    a,b=parent[4:5]
    o=n+1
    seam=facet(e...,o)
    children=Cell[facet(d...,o) for d in facets(parent)]
    cells=[C;children]
    # Deterministic prime-field positions. No claim of a real
    # embedding is made for these reductions.
    X=zeros(K,4,o)
    x=seed
    for k=1:4n
        x=mod(x*48271,2147483647)
        X[k]=K(x)
    end
    weights=edge_limit ? K[2,3,0].*inv(K(5)) : K[2,3,4].*inv(K(9))
    X[:,o]=X[:,1:3]*weights
    ports=Dict{Port,Vector{Int}}()
    for (i,c) in enumerate(cells),d in facets(c)
        push!(get!(ports,d,Int[]),i)
    end
    sign=orientations(cells,ports)
    ext=Set(d for (d,vs) in ports if length(vs)==1)
    boundary=Set(f for d in ext for f in facets(d))
    da,db=facet(e...,a),facet(e...,b)
    absent=edge_limit ? (1,2,o) : (0,0,0)
    axial=Dict(seam=>facets(seam)[1])
    if edge_limit
        for i in (a,b)
            axial[facet(1,2,i,o)]=(1,2,i)
        end
    end
    H=Dict(d=>normal(X,d) for d in keys(ports) if !haskey(axial,d))
    if edge_limit
        for i in (a,b)
            H[facet(1,2,i,o)]=H[facet(e...,i)]
        end
    end
    ref=Dict{Face,Port}()
    for d in sort(collect(keys(H))),f in facets(d)
        ref[f]=d
    end
    for f in facets(seam)
        ref[f]=da
    end
    # Orient the repeated poles alike. Choose the opposite
    # orientation on the singleton to give the same traversal.
    flip=Dict(f=>1 for f in keys(ref))
    for (j,f) in enumerate(facets(seam))
        flip[f]=(-1)^(j+1)
    end
    P=Dict{Face,Mat}()
    U=Dict{Face,Mat}()
    V=Dict{Face,Mat}()
    A=Dict{Face,K}()
    W0=plane(X,e)
    A0=root(-det2(W0))
    for f in sort(collect(keys(ref)))
        f==absent && continue
        W=plane(X,f)
        j=findfirst(==(f),facets(seam))
        area=isnothing(j) ? root(-det2(W)) : j==4 ? A0 : weights[j]*A0
        if edge_limit && o in f && f[2] in (a,b) && f[1] in (1,2)
            area=weights[3-f[1]]*root(-det2(plane(X,(1,2,f[2]))))
        end
        @assert area^2==-det2(W)
        A[f]=area
        R=W.*(flip[f]/area)
        P[f]=(I2+R).*inv(K(2))
        @assert P[f]*P[f]==P[f]
        U[f]=hcat(P[f][:,1],(I2-P[f])[:,2])
        V[f]=inv2(U[f])*inv2(H[ref[f]])
    end
    rim=facets(seam)[1]
    for f in facets(seam)[1:3]
        f==absent && continue
        @assert P[f]==P[rim]==I2-P[e]
    end
    Kb=V[rim]*H[db]*U[rim]
    beta=Kb[2,2]/Kb[1,1]
    @assert !iszero(beta) && beta!=1
    # Tangents fixed by three wing areas, two barycentric
    # coordinates and one area with a nonconstant height derivative.
    removed=edge_limit ? Set([rim]) : Set([facets(seam)[1],facets(seam)[2],facet(o,1,a)])
    for (edge,ring) in stars
        p=first(setdiff(collect(Iterators.flatten(ring)),collect(Iterators.flatten(rims))))
        push!(removed,facet(edge...,p))
    end
    (;axial,absent,cells,ports,ext,boundary,seam,da,db,sign,X,A,H,P,U,V,flip,beta,rim,removed,parent,o)
end
# Use the same CP columns, frame gauges and removed spin for all
# three angular residues. Only their paired normal matrices change.
function edge_lines(D)
    @assert D.absent==(1,2,D.o)
    J=D.parent[3:5]
    port(i)=facet(1,2,i,D.o)
    base(i,j)=facet(1,2,i,j)
    axis(i)=facet(1,2,i)
    P,U,V,flip,axial=copy.((D.P,D.U,D.V,D.flip,D.axial))
    for i in J
        ref=base(i,first(setdiff(J,i)))
        axial[port(i)]=facets(port(i))[1]
        for (j,f) in enumerate(facets(port(i)))
            f==D.absent && continue
            flip[f]=(-1)^(j+1)
            P[f]=(I2+plane(D.X,f).*(flip[f]/D.A[f])).*inv(K(2))
            @assert P[f]^2==P[f]
            U[f]=hcat(P[f][:,1],(I2-P[f])[:,2])
            V[f]=inv2(U[f])*inv2(D.H[ref])
        end
        @assert P[axial[port(i)]]==I2-P[axis(i)]
    end
    map(J) do i
        H=copy(D.H)
        for j in J
            i==j || (H[port(j)]=D.H[base(i,j)])
        end
        j,k=setdiff(J,i)
        seam=port(i)
        rim=axial[seam]
        da,db=base(i,j),base(i,k)
        B=V[rim]*D.H[db]*U[rim]
        beta=B[2,2]/B[1,1]
        @assert !iszero(beta) && beta!=1
        merge(D,(;seam,rim,da,db,P,U,V,flip,H,beta,axial))
    end
end
function chart(D;reverse_gauge=false)
    # A central cell is pinned through a supplied old facet.
    # Vertex gauge removes both chiral copies on the pin.
    pins=Port[]
    for c in D.cells
        list=facets(c)
        j=(reverse_gauge ? findlast : findfirst)(d->d in D.ext,list)
        if j!==nothing
            push!(pins,list[j])
        elseif D.o in c
            push!(pins,facet(setdiff(c,D.o)...))
        else
            # Choose a wing-facing facet (one core vertex omitted).
            push!(pins,list[1])
        end
    end
    @assert allunique(pins)
    cursor=0
    fresh()=(cursor+=1)
    frame=Dict{Tuple{Int,Port},Tuple{Vector{Int},Vector{Int}}}()
    for d in sort(collect(keys(D.ports)))
        vs=D.ports[d]
        # On each seam kill the left copy at a nonpinned incidence.
        zeroX=length(vs)==2 ? first(i for i in (reverse_gauge ? reverse(vs) : vs) if pins[i]!=d) : 0
        for i in vs
            x=[(i==zeroX || d==pins[i]) ? 0 : fresh() for _=1:3]
            y=[d==pins[i] ? 0 : fresh() for _=1:3]
            if haskey(D.axial,d)
                # The two diagonal directions are the two axial slides.
                if i==zeroX
                    y[1]=0
                else
                    x[1]=0
                end
            end
            frame[i,d]=(x,y)
        end
    end
    cp=Dict{Tuple{Int,Face},Tuple{Int,Int}}()
    for (i,c) in enumerate(D.cells),d in facets(c),f in facets(d)
        f==D.absent && continue
        haskey(cp,(i,f)) || (cp[i,f]=(fresh(),fresh()))
    end
    spin=Dict(f=>(f in D.removed ? 0 : fresh()) for f in sort(collect(keys(D.A))))
    # Compress the discarded axial variables.
    collectidx=sort!(unique!([reduce(vcat,[vcat(x,y) for (x,y) in values(frame)]); reduce(vcat,collect.(values(cp)));collect(values(spin))]))
    @assert first(collectidx)==0 && length(collectidx)==cursor+1-2length(D.axial)
    remap=Dict(x=>i-1 for (i,x) in enumerate(collectidx))
    frame=Dict(k=>([remap[i] for i in x],[remap[i] for i in y]) for (k,(x,y)) in frame)
    cp=Dict(k=>(remap[x],remap[y]) for (k,(x,y)) in cp)
    spin=Dict(f=>remap[v] for (f,v) in spin)
    (;frame,cp,spin,n=cursor-2length(D.axial),pins)
end
const Term=Tuple{K,Form,Form}
function form(iv,B,a,b)
    Pair{Int,K}[ix=>M[a,b] for (ix,M) in zip(iv,B) if ix!=0 && !iszero(M[a,b])]
end
function halfedge!(terms,D,C,i,d,f,sgn)
    x,y=C.frame[i,d]
    z,w=C.cp[i,f]
    u,v=D.U[f],D.V[f]
    if haskey(D.axial,d)
        u=inv2(D.U[D.axial[d]])*u
        v=v*inv2(D.V[D.axial[d]])
    end
    ui,vi=inv2(u),inv2(v)
    L=[ui*M*u for M in sigma]
    R=[v*M*vi for M in sigma]
    p,q,r=form(x,L,2,1),form(x,L,1,2),form(x,L,1,1)
    P,Q,T=form(y,R,1,2),form(y,R,2,1),form(y,R,1,1)
    b=D.A[f]*sgn/2
    j=C.spin[f]
    if j!=0
        push!(terms,(K(sgn)/2,Pair{Int,K}[j=>K(1)],r),(-K(sgn)/2,Pair{Int,K}[j=>K(1)],T))
    end
    g=Pair{Int,K}[z=>K(1)]
    h=Pair{Int,K}[w=>K(1)]
    push!(terms,(b/2,p,q),(-b/2,P,Q),(b,g,q),(-b,h,Q))
    [g;p],[h;P]
end
function assemble(D,C)
    # Terms are coefficients of scalar products of linear functionals
    # in the logarithm. Each term contributes two ordered Hessian entries.
    fixed=Term[]
    direct=Term[]
    reciprocal=Term[]
    for d in sort(collect(keys(D.ports)))
        vs=D.ports[d]
        @assert iszero(sum((-1)^j*D.flip[f]*D.A[f]*traceless(D.P[f]) for (j,f) in enumerate(facets(d)) if f!=D.absent))
        for (j,f) in enumerate(facets(d))
            f==D.absent && continue
            if d==D.seam
                H=inv2(D.V[D.rim])*K[1 0;0 2]*inv2(D.U[D.rim])
            else
                H=D.H[d]
            end
            Q=D.V[f]*H*D.U[f]
            @assert iszero(Q[1,2]) && iszero(Q[2,1])
            h=Q[2,2]/Q[1,1]
            out=fixed
            if d==D.seam
                # A signed subarea may put a private leg on the old pole.
                same=D.P[f]==D.P[D.rim]
                @assert same || D.P[f]==I2-D.P[D.rim]
                @assert h==(same ? K(2) : inv(K(2)))
                out=same ? direct : reciprocal
                h=K(1)
            end
            A=D.A[f]*h
            g1,g2=Form[],Form[]
            for i in vs
                k=findfirst(==(d),facets(D.cells[i]))
                sgn=D.sign[i]*D.flip[f]*(-1)^(k+j)
                u,v=halfedge!(fixed,D,C,i,d,f,sgn)
                push!(out,(-A/2,u,v))
                push!(sgn==1 ? g1 : g2,sgn==1 ? u : v)
            end
            if length(vs)==2
                @assert length(g1)==length(g2)==1
                push!(out,(A,g1[1],g2[1]))
            end
        end
    end
    measured=sort([C.spin[f] for f in D.boundary])
    @assert minimum(measured)>0
    (;fixed,direct,reciprocal,measured,n=C.n)
end
function addterms!(A,terms,t=K(1))
    for (s,X,Y) in terms,(i,x) in X,(j,y) in Y
        h=s*t*x*y
        A[i][j]=get(A[i],j,K(0))+h
        A[j][i]=get(A[j],i,K(0))+h
    end
end
function varying(E)
    sort(unique(i for (h,X,Y) in [E.direct;E.reciprocal] for (i,x) in [X;Y]))
end
end