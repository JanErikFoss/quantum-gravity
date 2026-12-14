include("spinfoam_uniform_signed_mesh.jl")

const grav_edges=[(a,b) for a in 1:4 for b in a+1:5]
const grav_faces=[(a,b,c) for a in 1:3 for b in a+1:4 for c in b+1:5]
const grav_edgex=Dict(edge=>i for (i,edge) in pairs(grav_edges))
const overspanned_edges=[[(d>>i)&1 for i in 0:3] for d in 1:15]
const overspanned_index=Dict(Tuple(d)=>i for (i,d) in pairs(overspanned_edges))

function grav_local_geometry(q)
    T=eltype(q)
    e(i,j)=i==j ? zero(T) : q[grav_edgex[minmax(i,j)]]
    gram=[(e(1,i)+e(1,j)-e(i,j))/2 for i in 2:5,j in 2:5]
    frame=vcat(-ones(T,1,4),Matrix{T}(I,4,4))
    n=(frame/gram)*frame'
    gramdet=det(gram)
    @assert gramdet<0 && maximum(diag(n))<0
    out=map(grav_faces) do (a,b,c)
        x,y,z=e(a,b),e(b,c),e(a,c)
        A=sqrt((x+y+z)^2-2(x*x+y*y+z*z))/4
        i,j=setdiff(1:5,(a,b,c))
        theta=-sign(n[i,j])*asinh(2A/sqrt(-gramdet*n[i,i]*n[j,j]))
        (;A,theta)
    end
    return (;A=[x.A for x in out],theta=[x.theta for x in out])
end

# The shape of one simplex need not arise from a common layer chart.
# Central differences of its area and dihedral jets use the same
# squared-length coordinates in both the uniform and corrugated mesh.
function grav_local_hessian(q)
    h=big"1e-25"
    derivatives=map(eachindex(q)) do i
        plus=copy(q); minus=copy(q)
        plus[i]+=h; minus[i]-=h
        r,l=grav_local_geometry(plus),grav_local_geometry(minus)
        (;dA=(r.A-l.A)/(2h),dtheta=(r.theta-l.theta)/(2h))
    end
    dtheta=hcat(getproperty.(derivatives,:dtheta)...)
    raw=hcat(getproperty.(derivatives,:dA)...)'*dtheta
    @assert norm(raw-raw')<1e-38
    (;H=(raw+raw')/2,dtheta)
end

function grav_mesh_data(S)
    signmat=Diagonal(BigFloat[1,1,1,-1])
    G=S'*signmat*S
    defects=Dict{NTuple{8,Int},BigFloat}()
    data=map(chambers) do v
        d=[v[:,b]-v[:,a] for (a,b) in grav_edges]
        types=[overspanned_index[Tuple(x)] for x in d]
        centers=hcat([(v[:,a]+v[:,b])./2 for (a,b) in grav_edges]...)
        q=[dot(x,G*x) for x in d]
        result=grav_local_geometry(q)
        for ((a,b,c),θ) in zip(grav_faces,result.theta)
            key=Tuple(vcat(v[:,b]-v[:,a],v[:,c]-v[:,a]))
            defects[key]=get(defects,key,big"0.0")+θ
        end
        jet=grav_local_hessian(q)
        (;jet...,types,centers,v)
    end
    return (;data,defects,signmat,G)
end

function grav_symbol(data,k)
    H=zeros(Complex{BigFloat},15,15)
    for s in data
        f=cis.(s.centers'*k)
        H[s.types,s.types] .+= s.H.*(conj.(f)*transpose(f))
    end
    return Hermitian(H)
end

function grav_continuum(k,η,basis)
    p=η*k
    return [dot(k,p)*(tr(η*e*η*f)-tr(η*e)*tr(η*f)) -
            2dot(e*p,η*f*p) + tr(η*e)*dot(p,f*p) + tr(η*f)*dot(p,e*p)
            for e in basis,f in basis]
end

function grav_metric_kernel(data,S,E,N,kp)
    k=S'*kp
    H=grav_symbol(data,k)
    wd=[dot(k,d)/2 for d in overspanned_edges]
    R=[iszero(w) ? one(w) : sin(w)/w for w in wd].*E
    C=R'*H*R-(R'*H*N)*((N'*H*N)\(N'*H*R))
    return (;C,H,wd)
end

function grav_tt_schur(C;hermitian=true,return_lift=false)
    # Synchronous gauge h_{μ4}=0, valid at nonzero frequency.
    # Six residual spatial components in order 11,12,13,22,23,33.
    T=typeof(real(zero(eltype(C))))
    lift=zeros(T,10,6)
    q=inv(sqrt(T(2)))
    lift[1,1]=q;lift[5,1]=-q
    lift[2,2]=q
    lift[1,3]=lift[5,3]=q
    lift[3,4]=q;lift[6,5]=q;lift[8,6]=1
    A=lift'*C*lift
    aux=A[3:6,3:6]
    relax=aux\A[3:6,1:2]
    effective=A[1:2,1:2]-A[1:2,3:6]*relax
    return_lift && return (;effective=hermitian ? Hermitian(effective) : effective,metric=lift[:,1:2]-lift[:,3:6]*relax)
    return hermitian ? Hermitian(effective) : effective
end

function grav_hermitian_pair(A)
    x,y=real(A[1,1]),real(A[2,2])
    d=sqrt(abs2((x-y)/2)+abs2(A[1,2]))
    return [(x+y)/2-d,(x+y)/2+d]
end

function grav_dispersion(data,S,E,N,volume)
    for p in big"0.00125".*big"0.5".^(0:4)
        function tt(c)
            kp=BigFloat[0,0,p,p*c]
            C=grav_metric_kernel(data,S,E,N,kp).C
            return grav_hermitian_pair(grav_tt_schur(C))/(volume*p^2)
        end
        spec=tt(one(p))
        sounds=map(1:2) do i
            delta=big"0.01"
            a,b=1-delta,1+delta
            while !(tt(a)[i]<0<tt(b)[i]) && delta<big"0.20"
                delta*=2
                a,b=1-delta,1+delta
            end
            if !(tt(a)[i]<0<tt(b)[i])
                println((;uniform_graviton_no_bracket=true,p=Float64(p),i,
                          low=Float64.(tt(a)),high=Float64.(tt(b)),on_null=Float64.(spec)))
                return big"NaN"
            end
            for step in 1:50
                c=(a+b)/2
                if tt(c)[i]<0
                    a=c
                else
                    b=c
                end
            end
            return (a+b)/2
        end
        slopes=[isnan(s) ? s : (tt(s+big"1e-8")[i]-tt(s-big"1e-8")[i])/big"2e-8" for (i,s) in pairs(sounds)]
        println((;uniform_graviton_dispersion=true,p=Float64(p),c=Float64.(sounds),
                  cminus1=Float64.(sounds.-1),slope=Float64.(slopes),on_null=Float64.(spec)))
    end
end

function grav_run()
    S=Diagonal(sqrt.(BigFloat[uniform_scale,uniform_scale,uniform_scale,1]))*BigFloat.(uniform_M)
    (;data,defects,signmat,G)=grav_mesh_data(S)
    volume=abs(det(S))
    println((;uniform_graviton_background=true,volume=Float64(volume),hinge_types=length(defects),
              max_flat_defect=Float64(maximum(abs,values(defects)))))
    basis=map([(i,j) for i in 1:4 for j in i:4]) do (i,j)
        e=zeros(BigFloat,4,4)
        e[i,j]=e[j,i]=1
        e
    end
    E=[dot(S*d,e*S*d) for d in overspanned_edges,e in basis]
    H0=grav_symbol(data,zeros(BigFloat,4))
    N=BigFloat.(svd(Float64.(E);full=true).U[:,11:15])
    @assert norm(H0*E)<1e-37
    println((;uniform_graviton_zero=true,metric_lift_rank=rank(Float64.(E)),
              extra_eigenvalues=eigvals(Symmetric(Float64.(real(N'*H0*N))))))
    for (mode,k0) in ((:static,BigFloat[1,2,-1,0]),(:timelike,BigFloat[1,0,1,3]),(:null,BigFloat[0,0,1,1]))
        for ep in big"0.02".*big"0.5".^(0:7)
            kp=ep*k0
            # Squared geodesic lengths of continuum plane waves to first order.
            (;C,H,wd)=grav_metric_kernel(data,S,E,N,kp)
            gauge=reduce(vcat,[4im*sin(w).*transpose(BigFloat.(d))*G for (w,d) in zip(wd,overspanned_edges)])
            F=grav_continuum(kp,signmat,basis)
            coeff=real(dot(F,C))/sum(abs2,F)/volume
            error=norm(C-coeff*volume*F)/norm(C)
            pol=zeros(BigFloat,10)
            pol[1]=1;pol[5]=-1
            if mode==:null
                reltt=norm(C*pol)/(volume*dot(kp,kp))
            else
                reltt=big"NaN"
            end
            println((;uniform_graviton=true,mode,ep=Float64(ep),k2=Float64(dot(kp,signmat*kp)),
                      gauge_error=Float64(norm(H*gauge)/(norm(H)*norm(gauge))),coefficient=Float64(coeff),
                      tensor_error=Float64(error),null_tt=Float64(reltt)))
        end
    end
    grav_dispersion(data,S,E,N,volume)
end

if abspath(PROGRAM_FILE)==@__FILE__
    setprecision(256) do
        grav_run()
    end
end
