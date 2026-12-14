using LinearAlgebra, Serialization, Test
function transport(r,g,c)
    # Product rule for the geometry dependent ratio of the two action differences.
    p=g.c.grad[1:19]-g.a.grad
    L=(r.G-c*p)/g.change
    linear=p*transpose(L)+L*transpose(p)
    x=g.a.scale
    Π=I-x*x'/dot(x,x)
    prediction=c*r.D+Π*linear*Π
    @test norm((c*r.D+linear)*x-g.change*L)<1e-8*norm(r.D)
    err(x)=norm(x-r.Q)/norm(r.D)
    proj(x)=x-r.D*(dot(r.D,x)/dot(r.D,r.D))
    best=err(r.coef*r.D)
    shape=norm(proj(prediction-r.Q))/norm(r.D)
    (;c,L,linear,prediction,raw=err(c*r.D+linear),cerr=err(c*r.D),best,full=err(prediction),shape,ratio=shape/best)
end
function run_product(reg,act,forms)
    @testset "Derivative transport" begin
        for k in sort(collect(keys(forms));by=t->(t[3],abs(t[1]),t[2]))
            u,v,γ=k
            r=forms[k]
            g=reg[(u,v)]
            t=transport(r,g,act[k].actual)
            @test abs(dot(g.a.scale,t.L))<1e-7
            @test norm(t.prediction*g.a.scale)<1e-7*norm(r.D)
            println("PRODUCT ",(;k,t.best,t.raw,t.full,t.ratio))
        end
    end
end
if abspath(PROGRAM_FILE)==@__FILE__
    run_product(deserialize.(ARGS)...)
end