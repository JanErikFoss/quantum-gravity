include("audit_overlap_metric_joint_branches.jl")

function pc_fold_jet(T,w,v)
    q=T.jet(w)
    isnothing(q) && return nothing
    Q=q.Q[2:end,2:end]
    h=2e-4/max(norm(v),.1)
    direction=[0.0im;v]
    plus=T.jet(w+h*direction)
    minus=T.jet(w-h*direction)
    (isnothing(plus) || isnothing(minus)) && return nothing
    dQ=(plus.Q-minus.Q)/(2h)
    (;q,Q,dQ)
end

function pc_fold_approach(T,initial)
    node=initial
    for k in 1:28
        node.hard_min<7e-4 && break
        w=node.w
        q=T.jet(w)
        E=svd(q.Q[2:end,2:end])
        direction=[1.;node.slope]
        h=5e-4/max(norm(direction),1.)
        plus=T.jet(w+h*direction)
        minus=T.jet(w-h*direction)
        (isnothing(plus) || isnothing(minus)) && break
        dQ=(plus.Q[2:end,2:end]-minus.Q[2:end,2:end])/(2h)
        drift=dot(E.U[:,end],dQ*E.V[:,end])
        abs(drift)>1e-10 || break
        step=-conj(drift)/abs(drift)*min(.04,.34*E.S[end]/abs(drift))
        accepted=false
        for alpha in (1.,.5,.25,.125,.0625)
            ds=step*alpha
            next=pc_soft_state(T,w[1]+ds,w+ds*direction;normalized=false)
            isnothing(next) && continue
            if next.hard_min<node.hard_min
                node=next
                accepted=true
                break
            end
        end
        accepted || break
    end
    node
end
function pc_fold_newton(T,initial)
    n=length(initial.w)-1
    w=copy(initial.w)
    v=svd(T.jet(w).Q[2:end,2:end]).V[:,end]
    covector=adjoint(v)
    residual(q,u)=vcat(q.g[2:end],q.Q[2:end,2:end]*u,covector*u-1)
    for iteration in 0:22
        state=pc_fold_jet(T,w,v)
        isnothing(state) && return nothing
        (;q,Q,dQ)=state
        r=residual(q,v)
        defect=norm(r,Inf)
        if defect<4e-7
            svals=svdvals(Q)
            b=-sum(v.*q.Q[2:end,1])
            c=-sum(v.*(dQ[2:end,2:end]*v))
            return (;w,v,defect,iteration,b,c,condition=svals[end-1],null=svals[end],
                action=T.action(w),disk=overlap_segment_disks(T.M,T.x,T.x+T.X*w))
        end
        J=[-q.Q[2:end,1:1] -Q zeros(ComplexF64,n,n);
            dQ[2:end,1:1] dQ[2:end,2:end] Q;
            zeros(ComplexF64,1,n+1) covector]
        update=-(J\r)
        accepted=false
        for alpha in (1.,.5,.25,.125,.0625,.03125,.015625)
            next_w=w+alpha*update[1:n+1]
            next_v=v+alpha*update[n+2:end]
            q_next=T.jet(next_w)
            isnothing(q_next) && continue
            if norm(residual(q_next,next_v))<norm(r)
                w=next_w
                v=next_v
                accepted=true
                break
            end
        end
        if !accepted
            println("JOINT FOLD STALL ",(;iteration,defect,s=w[1],null=minimum(svdvals(Q))))
            return nothing
        end
    end
    nothing
end

function pc_fold_circle(T,fold,radius;panels=32)
    start=fold.w[1]+radius
    shift=sqrt(-2fold.b*radius/fold.c)
    pair=map((-1,1)) do sign
        pc_soft_state(T,start,fold.w+[0.0im;sign*shift*fold.v];normalized=false)
    end
    any(isnothing,pair) && return nothing
    a,b=pair
    current=a
    first_gap=norm(a.w-b.w,Inf)
    minhard=Inf
    mismatches=Tuple{Float64,Float64}[]
    for lap in 1:2
        for index in 1:panels
            next=fold.w[1]+radius*cispi(2index/panels)
            ds=next-current.w[1]
            guess=current.w+ds*[1.;current.slope]
            result=pc_soft_state(T,next,guess;normalized=false)
            isnothing(result) && return nothing
            current=result
            minhard=min(minhard,current.hard_min)
        end
        push!(mismatches,(norm(current.w-a.w,Inf),norm(current.w-b.w,Inf)))
    end
    (;radius,first_gap,action_gap=a.action-b.action,mismatches,minhard)
end

function pc_fold_from_contour(T,target)
    path=pc_soft_path(T,sign(target),abs(target),.18;normalized=true,verbose=false)
    node=last(path)
    abs(node.t-target)<1e-8 || error("Cannot reach fold seed")
    s=node.w[1]
    current=pc_soft_state(T,target,node.w;normalized=true)
    best=current
    for alpha in range(0,1;length=19)[2:end]
        next=s+alpha*(real(s)-s)
        guess=current.w+(next-current.w[1])*[1.;current.slope]
        current=pc_soft_state(T,next,guess;normalized=false)
        isnothing(current) && error("Fold-seed connector lost its hard root")
        current.hard_min<best.hard_min && (best=current)
    end
    println("JOINT FOLD SEED ",(;target,s=best.w[1],best.hard_min,best.residual))
    flush(stdout)
    closer=pc_fold_approach(T,best)
    println("JOINT FOLD APPROACH ",(;s=closer.w[1],closer.hard_min,closer.residual))
    flush(stdout)
    pc_fold_newton(T,closer)
end

function pc_fold_audit(d,gamma,fraction,flat,u,v,target,arithmetic)
    _,T,_=pc_joint_cap_fixture(d,gamma,fraction,flat,u,v,arithmetic)
    fold=pc_fold_from_contour(T,target)
    if isnothing(fold)
        println("JOINT FOLD UNRESOLVED")
        return
    end
    println("JOINT FOLD ROOT ",(;s=fold.w[1],fold.defect,fold.condition,fold.null,
        fold.iteration,fold.b,fold.c,fold.action,fold.disk))
    flush(stdout)
    for radius in (.02,.01,.005)
        result=pc_fold_circle(T,fold,radius)
        println("JOINT FOLD CIRCLE ",result)
        flush(stdout)
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    arithmetic=Base.require(Base.PkgId(Base.UUID("497a8b3b-efae-58df-a0af-a86822472b78"),"DoubleFloats")).Double64
    Base.invokelatest(pc_fold_audit,parse.(Float64,split(ARGS[2],",")),
        parse(Float64,ARGS[3]),parse(Float64,ARGS[4]),parse.(Float64,split(ARGS[5],",")),
        parse(Float64,ARGS[6]),parse(Float64,ARGS[7]),parse(Float64,ARGS[8]),arithmetic)
end
