isdefined(@__MODULE__, :pc_rg_action_gradient) || include("audit_slab_pachner24_regge.jl")
isdefined(@__MODULE__, :pc33_path) || include("spinfoam_slab_overlap_moves.jl")

function pc33_regge_setup(which)
    P=pc33_path(which);K=pc24_rational_embedding()
    edge=P.F.diag
    E=sort!(unique(reduce(vcat,pc_rg_edges.(P.S.cells))))
    E=vcat(filter(!=(edge),E),[edge])
    q=Dict(e=>begin
        x=K.X[:,e[1]]-K.X[:,e[2]]
        BigFloat(dot(x,K.metric*x))
    end for e in E)
    (;P,K,E,q,edge)
end

function pc33_regge_solve(P,q,E,initial)
    q=copy(q)
    e=last(E)
    q[e]=initial
    for it in 1:12
        residual=pc_rg_action_gradient(P.S.cells,q,E).gradient[end]
        abs(residual)<big"1e-66" && return q
        h=big"1e-36"
        plus=copy(q);minus=copy(q)
        plus[e]+=h;minus[e]-=h
        deriv=(pc_rg_action_gradient(P.S.cells,plus,E).gradient[end]-
               pc_rg_action_gradient(P.S.cells,minus,E).gradient[end])/(2h)
        q[e]-=residual/deriv
    end
    error("unable to solve stationary common edge")
end

function pc33_flat_regge(which,h)
    (;P,K,E,q,edge)=pc33_regge_setup(which)
    Ee=E[1:end-1]
    d=pc_rg_hessian(P.S.add,q,E,h)-pc_rg_hessian(P.S.near,q,E,h)
    tA=P.F.tet; tB=P.G.tet
    function slope(t)
        map(Ee) do e
            r=q[e]*h
            u=copy(q);u[e]+=r
            v=copy(q);v[e]-=r
            (pc_rg_flat_diagonal(u,t,edge...)-pc_rg_flat_diagonal(v,t,edge...))/(2r)
        end
    end
    a,b=slope(tA),slope(tB)
    wA=[-a;1];wB=[-b;1]
    c0=pc_rg_action_gradient(P.base,q,E)
    mid=pc_rg_action_gradient(P.F.cells,q,E)
    fin=pc_rg_action_gradient(P.S.cells,q,E)
    H=pc_rg_hessian(P.base,q,E,h)
    M=pc_rg_hessian(P.F.cells,q,E,h)
    V=pc_rg_hessian(P.S.cells,q,E,h)
    schur(A)=A[1:end-1,1:end-1]-A[1:end-1,end]*transpose(A[end,1:end-1])/A[end,end]
    lA=M[end,end];lB=d[end,end]
    lE=lA*lB/(lA+lB)
    fact=lB*wB*wB'
    normal=a-b
    predicted=lE*normal*normal'
    response=schur(V)-H[1:end-1,1:end-1]
    T=I-normal*normal'/sum(abs2,normal)
    displacement=[sin(big(i+j)) for i in 1:4,j in 1:10]
    physical=[2dot(K.X[:,u]-K.X[:,v],K.metric*(displacement[:,u]-displacement[:,v])) for (u,v) in Ee]
    report=(;which,edges=length(E),local_rank1=Float64(norm(d-fact)/norm(d)),
      first_rank1=Float64(norm(M-H-lA*wA*wA')/norm(M-H)),
      jumped_rank1=Float64(norm(V-H-lA*wA*wA'-lB*wB*wB')/norm(V-H)),
      action_change=Float64(max(abs(c0.action-fin.action),abs(mid.action-fin.action))),
      stationary=Float64(max(abs(mid.gradient[end]),abs(fin.gradient[end]))),
      close_mid=Float64(norm(schur(M)-H[1:end-1,1:end-1])/norm(H)),
      unrestricted_delta=Float64(norm(response)/norm(H)),
      corrected=Float64(norm(response-predicted)/norm(H)),
      flat_tangent=Float64(norm(T*response*T)/norm(H)),
      physical_vector_normal=Float64(abs(dot(normal,physical))/(norm(normal)*norm(physical))),
      hee_mid=Float64(lA),hee_final=Float64(V[end,end]),mismatch_strength=Float64(lE))
    println("OVERLAP REGGE ",report)
    @test report.local_rank1<1e-28 && report.first_rank1<1e-28 && report.jumped_rank1<1e-28
    @test report.close_mid<1e-28 && report.corrected<1e-28 && report.flat_tangent<1e-28
    @test report.physical_vector_normal<1e-28
    @test report.stationary<1e-60 && report.action_change<1e-65

    # Read the same incompatible length direction from relative areas.
    # This is a linearized geometric map, not a quantum area measurement.
    faces=sort!(collect(P.S.new.ext))
    J=zeros(BigFloat,length(faces),length(Ee))
    index=Dict(e=>i for (i,e) in enumerate(Ee))
    for (i,f) in enumerate(faces)
        e=pc_rg_edges(f); x,y,z=[q[k] for k in e]
        area2=(2(x*y+y*z+z*x)-x*x-y*y-z*z)/16
        for (k,v) in zip(e,(y+z-x,x+z-y,x+y-z))
            J[i,index[k]]=q[k]*v/(16area2)
        end
    end
    L=Float64.(J)
    relative_edges=[q[e] for e in Ee]
    w=Float64.(normal.*relative_edges); loggain=norm(w); w./=loggain
    fvec=Float64.(physical./relative_edges); fvec./=norm(fvec)
    Ksv=svdvals(L)
    readout=L'\w
    residual=norm(L'*readout-w)
    @test residual<1e-9
    strongest=sortperm(abs.(readout);rev=true)[1:4]
    println("OVERLAP BOUNDARY AREA READOUT ",(;which,nareas=length(faces),nlengths=length(Ee),
        cond=maximum(Ksv)/minimum(Ksv),last=last(Ksv),residual,noise_gain=norm(readout),
        leading=collect(zip(faces[strongest],readout[strongest]))))
    @test abs(dot(readout,L*fvec))<1e-10
    U=L*w; Vflat=L*fvec
    path=joinpath("..","output","SPINFOAM_OVERLAP_AREA_DIRECTIONS_"*string(which)*".csv")
    open(path,"w") do io
        println(io,"triangle,background_area,dlog_area_mismatch,dlog_area_flat,mismatch_readout")
        for (i,f) in enumerate(faces)
            x,y,z=[q[k] for k in pc_rg_edges(f)]
            a=sqrt(2(x*y+y*z+z*x)-x*x-y*y-z*z)/4
            println(io,join((join(f,"-"),Float64(a),U[i],Vflat[i],readout[i]),","))
        end
    end
    println("AREA DIRECTIONS ",(;path,loggain,flat_residual=abs(dot(readout,Vflat))))
    orient=normal/norm(normal)
    previous=big(1)
    for qstep in (big"1e-10",big"1e-12",big"1e-14")
        ext=copy(q)
        for (e,v) in zip(Ee,orient)
            ext[e]+=qstep*v
        end
        fA=pc_rg_flat_diagonal(ext,tA,edge...)
        fB=pc_rg_flat_diagonal(ext,tB,edge...)
        u=(lA*fA+lB*fB)/(lA+lB)
        endq=pc33_regge_solve(P,ext,E,u)
        sc=pc_rg_action_gradient(P.base,ext,E).action
        sr=pc_rg_action_gradient(P.S.cells,endq,E).action
        predicted=lE*(fA-fB)^2/2
        err=abs((sr-sc-predicted)/predicted)
        @test err<previous/30 && sign(sr-sc)==sign(predicted)
        previous=err
        println("OVERLAP NONLINEAR REGGE ",(;which,step=qstep,rerr=Float64(err),
                     axis_action=Float64(sr-sc),gap=Float64(fA-fB)))
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
setprecision(BigFloat,384) do
    for t in (:v2,:v7)
        pc33_flat_regge(t,big"1e-31")
    end
end




end

