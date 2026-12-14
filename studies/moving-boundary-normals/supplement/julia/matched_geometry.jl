include("geometry_bank.jl")
function build_matches(r,out,arithmetic,us;coordinates=s->(s,r.v))
    ispath(out) && error("Checkpoint exists")
    builder=packet_builder(r)
    (;D)=builder
    bank=Dict{Float64,NamedTuple}()
    for u in us
        flat,curvature=coordinates(u)
        model=packet_builder(merge(r,(;v=curvature)))
        sample=model.prepare(flat)
        n=length(D.faces)
        W=sample.packet.width
        a=Float64.(sample.sample.area)
        q=sample.sample.q
        J=Float64.([all(in(f),e) ? D.q[e]*pc_packet_darea(q,f,e) : big"0" for f in D.faces,e in D.Ee])
        H=hcat(r.flat,r.d)
        J2=J*H*r.fraction
        charts=map(sample.aligned.stages) do stage
            (;C,P)=stage_model(model,sample,stage)
            @assert P.areas[end-n+1:end]==a
            @assert P.widths[end-n+1:end,end-n+1:end]==W
            @assert all(P.groups[stage.S.problem.face_index[f]].col==length(P.areas)-n+i for (i,f) in enumerate(D.faces))
            T=pc_spin_reduced_saddle(C,arithmetic)
            A=(;X=T.X,r=0.,pieces=[(;x=T.x,half=zeros(ComplexF64,size(T.X,2)-1))])
            println("MATCHED ",(;u,n,edges=length(D.Ee),dim=size(T.X),T.saddle_residual))
            flush(stdout)
            (P,A)
        end
        bank[u]=(;charts,W,a,J,J2,faces=D.faces,edges=D.Ee)
        serialize(out,bank)
    end
end
function matched_main(mode)
    r=deserialize(ARGS[1])
    coordinates=mode==:flat ? (s->(s,r.v)) : mode==:curved ? (s->(0.,s)) : (s->(s,s/2))
    arithmetic=Base.require(Base.PkgId(Base.UUID("497a8b3b-efae-58df-a0af-a86822472b78"),"DoubleFloats")).Double64
    Base.invokelatest(build_matches,r,ARGS[2],arithmetic,parse.(Float64,ARGS[3:end]);coordinates)
end
if abspath(PROGRAM_FILE)==@__FILE__
    matched_main(:flat)
end
