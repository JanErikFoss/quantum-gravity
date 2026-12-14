
include("audit_overlap_extended_pair_track.jl")

function overlap_level_pair(F)
    geo(D,s)=begin
        q=pc_packet_bracketed_geometry(D,s)
        q.reason==:stationary || error("Classical branch: $(q.reason)")
        q
    end
    pair(s,guess)=overlap_pair_at(F.D,F.P,BigFloat(s),guess;geometry=geo)
    target=1.30147
    r=pair(1.,(F.primary,F.secondary));old=r
    for s in (1.025,1.05,1.075,1.1,1.125,1.15,1.175,1.2,1.225,1.25,1.275,1.3,target)
        h=r.s==old.s ? 0. : (s-r.s)/(r.s-old.s)
        q=pair(s,(r.a.z+h*(r.a.z-old.a.z),r.b.z+h*(r.b.z-old.b.z)))
        old=r;r=q
    end
    at(s,guess)=begin
        q=geo(F.D,BigFloat(s))
        S=overlap_micro_state(F.D.P.S.cells,q.fine)
        M=overlap_holomorphic_model(S,.025)
        a=overlap_full_stationary(M,F.P,guess[1]); b=overlap_full_stationary(M,F.P,guess[2])
        n=size(F.P,2)
        va=overlap_exact_big_action(M,F.P*a.z[1:n],a.z[n+1:end])
        vb=overlap_exact_big_action(M,F.P*b.z[1:n],b.z[n+1:end])
        (;a,b,M,d=ComplexF64(F.lambda*(vb-va)),s)
    end
    down=at(1.30145,(r.a.z,r.b.z));up=at(1.30150,(r.a.z,r.b.z))
    @test imag(down.d)<0<imag(up.d)
    for _ in 1:7
        s=(down.s+up.s)/2
        q=at(s,((down.a.z+up.a.z)/2,(down.b.z+up.b.z)/2))
        if imag(q.d)>0
            up=q
        else
            down=q
        end
    end
    (;q=abs(imag(down.d))<abs(imag(up.d)) ? down : up,range=(down.s,up.s))
end

function overlap_connection_report()
    BLAS.set_num_threads(1)
    F=overlap_pair_frame()
    R=overlap_level_pair(F)
    q=R.q; bracket=R.range
    M=q.M;P=F.P;lambda=F.lambda
    z0=q.a.z;z1=q.b.z
    C=reshape(z1-z0,:,1)
    E=nullspace(transpose(C))
    H=transpose(E)*q.a.H*E
    D=Diagonal(inv.(sqrt.(vec(maximum(abs,H;dims=2)))))
    T=takagi_tangent(D*H*D)
    N=E*D*T.Z*Diagonal(inv.(sqrt.(lambda*T.σ)))
    @test norm(lambda*transpose(N)*q.a.H*N-I)<1e-7
    start=collective_condition(M,P,z0,C,N,lambda,[0.],zeros(ComplexF64,size(N,2)))
    q0=start;y=start.y
    t=0.0im
    n=size(P,2)
    vals=[]
    centers=[z0]
    for x in range(.05,.95;length=19)
        target=q.d*(3x^2-2x^3)
        v=complex(x,imag(t))
        b=collective_condition(M,P,z0,C,N,lambda,[v],q0.y+vec(q0.slope)*(v-t))
        res=Inf
        for _ in 1:10
            gap=lambda*(b.value-start.value)-target
            res=abs(gap)
            res<8e-9 && break
            f=lambda*sum(vec(C).*[transpose(P)*b.jet.F;b.jet.B])
            w=v-gap/f
            b=collective_condition(M,P,z0,C,N,lambda,[w],b.y+vec(b.slope)*(w-v))
            v=w
        end
        @test res<2e-8
        push!(vals,(;x,t=v,res,minsv=b.minsv))
        push!(centers,b.state)
        t=v;q0=b
    end
    last=collective_condition(M,P,z0,C,N,lambda,[1.],q0.y+vec(q0.slope)*(1-t))
    @test norm(last.state-z1)<1e-7
    push!(centers,last.state)
    W=zeros(ComplexF64,length(z0),1)
    disk=overlap_contour_disks(M,P,[(;z,L=W) for z in centers])(0.)
    @test disk<1
    println("LOCAL STOKES CONNECTOR ",(;s=q.s,bracket,gap=q.d,
       max_error=maximum(v.res for v in vals),max_imag=maximum(abs(imag(v.t)) for v in vals),
       transverse_floor=minimum(v.minsv for v in vals),
       chart_disk=disk,last_distance=norm(last.state-z1),vals))
end

if abspath(PROGRAM_FILE)==@__FILE__
    setprecision(overlap_connection_report,320)
end

