include("r265_caps.jl")

# Recursive reflected tests. All paired child disks carry *every* interior
# seam at 2. Only the unpaired base child continues the reflection.
function fill266!(x,p)
    if p.center==0
        for (i,e) in enumerate(edges(p.corners))
            val=i==3 ? 0 : 2
            @assert get(x,e,val)==val
            x[e]=val
        end
        return
    end
    A,B,C=p.children
    fill265!(x,A,0)
    fill265!(x,B,0)
    fill266!(x,C)
end

function check266()
    rng=Xoshiro(266)
    N=2
    cell=mock265(rng)
    @testset "Nested positive test" begin
        for j=1:3,b=0:N
            p=patch(j+1)
            x=Dict{Tuple{Int,Int},Int}()
            foreach(q->fill266!(x,q),p.children)
            A,B,C=p.children[1].children
            expected=0.0
            for a=0:N
                H=nothing
                for c=0:N
                    W=dropdims(block(cell,C,x,x,(b,b,c),N),dims=3)*sqrt(b+1)
                    T=block(cell,A,x,x,(b,a,c),N)
                    @test T≈block(cell,B,x,x,(b,a,c),N)
                    r=size(T,3)
                    isnothing(H) && (H=zeros(r,r))
                    for k in axes(T,1)
                        M=T[k,:,:]
                        H.+=(c+1)*(M'*W*M)
                    end
                end
                direct=dropdims(block(cell,p.children[1],x,x,(b,b,a),N),dims=3)*sqrt(b+1)
                @test H≈direct atol=1e-12 rtol=1e-12
                if !isempty(H)
                    @test eigmin(Symmetric(H))>=-1e-10*max(1,norm(H))
                    expected+=(a+1)*tr(H^3)/(b+1)
                end
            end
            @test only(block(cell,p,x,x,(b,b,b),N))*sqrt(b+1)≈expected rtol=1e-9 atol=1e-12
        end
    end
    @testset "Projective comparison with entangled tests" begin
        for n=1:6,d=2:4,trial=1:5
            T=[randn(rng,d,d) for _=1:n]
            W=randn(rng,n,n)
            trial==1 && (W[1,:].=0)
            U=randn(rng,d,d,n)
            R=[sum(W[k,i]*U[:,:,k] for k=1:n) for i=1:n]
            H=sum(norm(sum(W[k,i]*T[i] for i=1:n))^2 for k=1:n)
            # The elementary coordinate bound below is independent of the
            # maximum-volume argument and checks the index pairing directly.
            L=sum(kron(T[i],R[i]) for i=1:n)
            @test opnorm(L)<=norm(U)*sqrt(H)+1e-10
            @test H≈sum((W'*W)[i,j]*dot(T[i],T[j]) for i=1:n,j=1:n) atol=1e-10
        end
    end
end
check266()

@testset "Uniform exponents" begin
    theta=1//10000
    for (base,floor) in ((503//1000,1//2),(2007//1000,2),(259//1000,0),(808//1000,0))
        @test (1-theta)*base-20theta>floor
    end
    for (base,floor) in ((516//1000,1//2),(237//100,2),(158//100,0))
        @test (99//100)*base-1//100>floor
    end
    delta=big(1)//10^12
    @test delta==theta*(big(1)//100)^4
    @test 79//100*2^4>=10
    @test 10*(1-delta)-2>1
    @test 10*(2-delta)>5
    rho=1-delta/6
    @test 3rho^2-rho-(2-delta)==delta/6+delta^2/12>0 && 2rho>1
    # Tree mixture on K5 missing the edge between the two endpoint copies.
    @test (2//3)*(2//3)==(2//3)*(1//3)+(1//3)*(2//3)==4//9
end
# Exact volume maximization over a finite test set. For 2 by 2 operators
# the two unit circles also admit an explicit norm bound between grid points.
@testset "Operator lifting from product tests" begin
    rng=Xoshiro(1266)
    directions=[[cospi(i/6),sinpi(i/6)] for i=0:5]
    for trial=1:12
        T=[randn(rng,2,2) for _=1:2]
        R=[randn(rng,3,3) for _=1:2]
        V=reduce(hcat,([dot(a,M*b) for M in T] for a in directions for b in directions))
        candidates=[(i,j) for i=1:35 for j=i+1:36]
        i,j=argmax(pair->abs(det(V[:,collect(pair)])),candidates)
        W=V[:,[i,j]]
        @test maximum(abs,W\V)<=1+1e-12
        Q=[sum(inv(W)[k,i]*T[i] for i=1:2) for k=1:2]
        @test maximum(opnorm,Q)<=1/cospi(1/12)^2+1e-11
        pairs=[sum(W[i,k]*R[i] for i=1:2) for k=1:2]
        L=sum(kron(T[i],R[i]) for i=1:2)
        @test L≈sum(kron(Q[k],pairs[k]) for k=1:2)
        @test opnorm(L)<=2maximum(opnorm,pairs)/cospi(1/12)^2+1e-11
    end
end