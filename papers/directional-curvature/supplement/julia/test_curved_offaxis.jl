include("curved_bulk_action.jl")
include("geometry_bank.jl")
function rebuild(r,forms,out)
    b=packet_builder(r)
    results=Dict{Tuple{Float64,Float64},NamedTuple}()
    ref=forms[(0.,-1.,.3)]
    Δ=ref.Q-ref.coef*ref.D
    E=eigen(Symmetric(imag.(Δ)))
    dir=E.vectors[:,argmax(abs.(E.values))]
    for h in (0.,-2e-5,2e-5,-1e-5,1e-5)
        model=packet_builder(merge(r,(;v=-1.)))
        sample=model.prepare(0.;shift=h*dir)
        stages=map(sample.aligned.stages) do stage
            (;C,P)=stage_model(model,sample,stage)
            A=(;X=C.P)
            (;P,A)
        end
        for γ in (.3,)
            a,c=map(stages) do ch
                g=(;phi=2ch.P.carrier/ch.P.gamma)
                prob=bulk_problem(ch.P,ch.A,g,γ)
                bulk_solve(prob;steps=4)
            end
            value=Float64(sample.sample.change)+(c.exact-a.exact)/(im*γ/2)
            results[(h,γ)]=(;value,reg=Float64(sample.sample.change),quad=Float64(sample.sample.change)+(c.quad-a.quad)/(im*γ/2))
            println("REBUILT ",(;h,γ,value))
            flush(stdout)
        end
        serialize(out,results)
    end
    function second(f,h)
        (f(results[(h,.3)])+f(results[(-h,.3)])-2*f(results[(0.,.3)]))/h^2
    end
    function extrap(f)
        (4*second(f,1e-5)-second(f,2e-5))/3
    end
    exact=extrap(z->z.value)
    classical=extrap(z->z.reg)
    quad=extrap(z->z.quad)
    target=dot(dir,ref.Q*dir)
    residual=exact-ref.coef*classical
    println("OFFAXIS ",(;exact,classical,quad,target,residual,err=abs(exact-target)/abs(residual),
        rel=abs(residual)/abs(exact),size=abs(residual)/norm(ref.D)))
    @test abs(classical-dot(dir,ref.D*dir))<1e-5*abs(residual)
    @test abs(exact-target)<1e-4*abs(residual)
end
rebuild(deserialize.(ARGS[1:2])...,ARGS[3])