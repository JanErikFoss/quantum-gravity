include("shifted_boundary_form.jl")
include("curved_bulk_action.jl")
include("boundary_normal_geometry.jl")
include("regge_source_bank.jl")
include("test_action_holdout.jl")
using Random
function outside(record,reg,act,forms,out)
    b=packet_builder(record)
    D=b.D
    rng=MersenneTwister(6819)
    U=svd(hcat(Float64.(D.w),record.flat,record.d)).U
    results=Dict()
    @testset "Independent boundary shapes" begin
        for (i,(v,h)) in enumerate([(-.75,.0005),(.75,.002),(-1.25,.005),(.25,.005)])
            d=randn(rng,19)
            shift=h*normalize(d-U*(U'*d))
            @test norm(U'*shift)<1e-12
            dx=Float64.(v*record.fraction*record.d+shift)
            sample=packet_builder(merge(record,(;v))).prepare(0.;shift)
            s=sample.sample
            theta=pc_packet_angles(D.P.base,s.q,D.faces)
            a,c=map(j->classical_stage(D,s,j,theta),1:2)
            g=(;a,c,dx,change=Float64(s.change))
            target=schur66(c.H)-a.H
            shapes=shape_frame(D,s;second=true)
            models=map(stage->stage_model(b,sample,stage),sample.aligned.stages)
            for γ in (.0003125,.1,.3,1.)
                predicted=transfer68(reg,act,forms,γ,g,target)
                values=map(1:2) do side
                    (;C,P)=models[side]
                    A=(;X=C.P)
                    geometry=side==1 ? a : c
                    root=bulk_solve(bulk_problem(P,A,geometry,γ))
                    response=shifted_stage(P,A,γ,root,shapes,geometry,side)
                    (;root,response)
                end
                left,right=values
                Q=right.response.full-left.response.full
                G=right.response.grad-left.response.grad
                actual=1+(right.root.exact-left.root.exact)/(im*γ/2*g.change)
                @test abs(sum(G.*a.scale)/g.change-actual)<1e-7
                @test norm(Q*a.scale)<1e-7*norm(target)
                coef=dot(target,Q)/norm(target)^2
                r=(;Q,G,D=target,coef)
                t=transport(r,g,actual)
                err=norm(predicted-Q)/norm(target)
                println("NEW ",(;i,v,h,γ,err,best=t.best,localerr=t.full,ratio=err/t.best))
                flush(stdout)
                results[(i,γ)]=(;v,h,dx,r,actual,predicted,g)
                serialize(out,results)
            end
        end
    end
end
outside(deserialize.(ARGS[1:4])...,ARGS[5])