using LinearAlgebra, Random, Test
BLAS.set_num_threads(1)

# Integrate the uncentred and centred formulas separately with Gauss-Legendre.
function rule(n)
    k = 1:n-1
    eig = eigen(SymTridiagonal(zeros(n), k ./ sqrt.(4k.^2 .- 1)))
    (eig.values .+ 1) ./ 2, eig.vectors[1,:].^2
end
@testset "Magnetic envelope" begin
    t, weights = rule(384)
    for n in (0,1,2,5,9,13), r in (0.02,0.5,1.7,3.0)
        b = 1 .- (1-exp(-2r)).*t
        u = exp(-2r).*t ./ b
        kernel = 1 .+ 4sinh(r/2)^2 .* t .* (1 .- t)
        total = 0.0
        for h in 0:n
            mass(x) = binomial(n,h) .* x.^h .* (1 .- x).^(n-h)
            uncentred = (n+1)*exp(-r).*sqrt.(mass(t).*mass(u))./b
            centred = (n+1)*dot(weights,mass(t)./kernel.^(1+n/2))
            @test dot(weights,uncentred) ≈ centred atol=2e-10
            @test centred <= 1+1e-10
            @test abs(dot(weights,uncentred.*cis.(0.4n.*log.(b)))) <= centred+1e-10
            total += centred
        end
        @test total <= (n==0 ? r/sinh(r) : 4/sinh(r/2)^2)+1e-9
    end
end

# Construct the invariant space directly from the total Casimir.
function generators(n)
    raising = diagm(1 => sqrt.([k*(n+1-k) for k in 1:n]))
    ((raising+raising')/2, (raising-raising')/(2im), Diagonal(n/2:-1:-n/2))
end
function carrier(ns)
    generators_by_leg = generators.(ns)
    dims = ns .+ 1
    total(axis) = sum(1:4) do k
        factors = [j == k ? generators_by_leg[j][axis] : Matrix{Float64}(I,dims[j],dims[j]) for j in 1:4]
        reduce(kron,reverse(factors))
    end
    eig = eigen(Hermitian(sum(total(a)^2 for a in 1:3)))
    @test minimum(eig.values) > -1e-10
    @test count(<(1e-10),eig.values) > 0
    eig.vectors[:,eig.values .< 1e-10]
end
function localcheck(ns,rng)
    C=carrier(ns)
    dims=ns .+ 1
    S=map(dims) do d
        U=Matrix(qr(randn(rng,ComplexF64,d,d)).Q)
        U*Diagonal(rand(rng,d))*U'
    end
    B=C'*reduce(kron,reverse(S))*C
    # Keep one trace for the angular average in the fifth moment.
    factor = prod(sqrt(real(tr(x)))*opnorm(x) / size(x,1)^0.25 for x in S)
    @test norm(B)^2.5 <= real(tr(B))*factor/sqrt(maximum(dims)) + 1e-12
    largest=sort(collect(dims),rev=true)
    @test norm(B)^2<=prod(sum(abs2,s) for s in S)/prod(largest[1:2])+1e-12
    pairs=prod(real(tr(s))*opnorm(s) for s in S)
    for i in 1:4
        d=dims[i]
        order=(i,filter(!=(i),1:4)...,5)
        T=reshape(permutedims(reshape(C,dims...,size(C,2)),order),d,:,size(C,2))
        partial=sum(T[j,:,:]*T[j,:,:]' for j in 1:d)
        @test norm(d*partial^2-partial)<1e-11
        @test tr(partial) ≈ size(C,2)
        @test opnorm(B)<=real(tr(S[i]))/d*prod(opnorm(S[j]) for j in 1:4 if j!=i)+1e-12
        @test real(tr(B))<=opnorm(S[i])/d*prod(real(tr(S[j])) for j in 1:4 if j!=i)+1e-12
        @test norm(B)^2<=pairs/d^2+1e-12
    end
end

@testset "partial trace and projected singular weights" begin
    rng=Xoshiro(105)
    for ns in ((0,2,2,2),(1,1,1,1),(2,2,2,2),(1,2,3,2),(3,3,2,4),(6,2,2,2))
        localcheck(ns,rng)
    end
end

# Full K5, doubled spin 1. Explicitly sum all 2^10 paired magnetic labels.
# The SVD bases at the two ends need not agree. Absorb dual bridges in them.
function k5check(rng,flat)
    edges=[(i,j) for i in 1:5 for j in i+1:5]
    incident=[[e for e in eachindex(edges) if v in edges[e]] for v in 1:5]
    basis()=Matrix(qr(randn(rng,ComplexF64,2,2)).Q)
    frames=[(basis(),basis()) for _ in edges]
    sig=[flat ? ones(2) : rand(rng,2) for _ in edges]
    C=carrier((1,1,1,1))
    nodes=map(1:5) do i
        legs=[frames[e][edges[e][1]==i ? 1 : 2] for e in incident[i]]
        C'*reduce(kron,reverse(legs))
    end
    vertex=zeros(ComplexF64,32)
    for m in CartesianIndices(ntuple(_->2,10))
        columns=map(1:5) do i
            idx=1+sum((m[e]-1)<<(j-1) for (j,e) in enumerate(incident[i]))
            nodes[i][:,idx]
        end
        vertex .+= prod(sig[e][m[e]] for e in 1:10)*reduce(kron,columns)
    end
    localnorm=prod(1:5) do i
        weights=reduce(kron,reverse(sig[incident[i]]))
        norm(nodes[i]*Diagonal(weights)*nodes[i]')
    end
    bound=prod(maximum(t)*sum(t) for t in sig)/2^5
    @test 0<norm(vertex)^2<=localnorm+1e-12
    @test localnorm<=bound+1e-12
    @test localnorm<=prod(sum(abs2,t) for t in sig)/2^5+1e-12
end
@testset "K5 contraction versus local bounds" begin
    rng=Xoshiro(531)
    for _ in 1:4, flat in (true,false)
        k5check(rng,flat)
    end
end

# Compare the physical magnetic coefficient with a separate Euler series.
# The series is used only in the rapidly converging small-distance region.
function euler_wedge(n, h, r, rho)
    a, b, c = 1+n/2+im*rho, h+1, n+2
    z = -expm1(-2r)
    value = term = 1.0 + 0.0im
    for k in 0:1000
        term *= (a+k)*(b+k)*z/((c+k)*(k+1))
        value += term
        abs(term) < 1e-16*abs(value) && return exp(-(b+im*rho)*r)*value
    end
    error("Euler series failed to settle")
end

@testset "Physical dimension and boost phase" begin
    t, weights = rule(192)
    for n in (0,1,2,5,9), r in (0.0,0.06,0.45,0.85), gamma in (-1.2,0.0,0.4)
        rho = gamma*n/2
        b = 1 .- (-expm1(-2r)).*t
        for h in 0:n
            mass = binomial(n,h).*t.^h.*(1 .- t).^(n-h)
            direct = (n+1)*exp(-(h+1+im*rho)*r) *
                     dot(weights, mass ./ b.^(1+n/2+im*rho))
            @test direct ≈ euler_wedge(n,h,r,rho) atol=2e-12
            iszero(r) && @test abs(direct-1) < 1e-12
            iszero(r) && n>0 && @test abs(direct/(n+1)-1) > 0.49
        end
    end
end

# Test endpoint covariance using the actual diagonal boost coefficient.
# Use independent directions on the sphere, then deliberately correlate them.
function endpoint(n, r, theta, phi; dual=false)
    _, y, z = generators(n)
    U = exp(-im*phi*z) * exp(-im*theta*y)
    diag = [euler_wedge(n,h,r,0.37n/2) for h in 0:n]
    S = U * Diagonal(abs.(diag)) * U'
    dual ? conj(S) : S
end
@testset "Independent angular average" begin
    t, weights = rule(10)
    for n in 0:6, dual in (true,false)
        S0 = endpoint(n,0.75,0.0,0.0; dual)
        mean = zeros(ComplexF64,n+1,n+1)
        for (x,w) in zip(t,weights), k in 0:12
            mean .+= (w/13) .* endpoint(n,0.75,acos(2x-1),2pi*k/13; dual)
        end
        @test norm(mean - tr(S0)/(n+1)*I) < 1e-12
    end
    # Four spin-one legs with the same direction have a constant invariant
    # trace, different from the product of their independent means.
    C = carrier((2,2,2,2))
    trace4(S) = real(tr(C'*reduce(kron,fill(S,4))*C))
    S = endpoint(2,0.83,0.0,0.0)
    @test trace4(S) ≈ trace4(endpoint(2,0.83,1.2,0.8)) atol=1e-12
    @test abs(trace4(S) - size(C,2)*(real(tr(S))/3)^4) > 1e-7
end

# Verify the local dimension inequality in integer
# arithmetic after clearing half powers by raising everything to power 20.
@testset "Admissibility and the second largest dimension" begin
    for a in 0:24, b in 0:a, c in 0:b, d in 0:c
        isodd(a+b+c+d) && continue
        m = max(0, 1 + (min(a+b,c+d) - max(a-b,c-d)) ÷ 2)
        m == 0 && continue
        D, E, F, G = big.((a+1,b+1,c+1,d+1))
        @test E*3 >= D && G >= m
        @test D*E*F*G*3 >= D^2*m^2
        @test m^4 * D^10 * m^6 <= 3^5 * (D*E*F*G)^5
    end
end

# Spatial coordinates of the future unit hyperboloid have density
# proportional to 1/sqrt(1+|x|^2). Move the fixed point to the free center.
function reanchor(z)
    x = z[1:3]
    energy = sqrt(1+dot(x,x))
    y = copy(z)
    y[1:3] = -x
    for i in (4,7,10)
        v = z[i:i+2]
        y[i:i+2] = v + (dot(x,v)/(1+energy)-sqrt(1+dot(v,v)))*x
    end
    y
end
function density(z)
    prod(i -> inv(sqrt(1+sum(abs2,z[i:i+2]))), 1:3:10)
end
@testset "Reanchoring the hyperbolic product measure" begin
    rng = Xoshiro(138)
    directions = eachcol(Matrix{Float64}(I,12,12))
    for trial in 1:16
        z = randn(rng,12)
        w = reanchor(z)
        @test reanchor(w) ≈ z atol=1e-11
        h = 1e-5
        jac = hcat([ (reanchor(z+h*v)-reanchor(z-h*v))/(2h) for v in directions ]...)
        @test density(w)*abs(det(jac)) ≈ density(z) rtol=1e-8
        @test abs(density(w)/density(z)-1) > 1e-5
    end
end

@testset "One fixed leg after averaging the other directions" begin
    rng = Xoshiro(139)
    for ns in ((0,2,2,2),(1,1,1,1),(2,2,2,2),(1,2,3,2))
        C = carrier(ns)
        for k in 1:4
            d = ns[k]+1
            X = randn(rng,ComplexF64,d,d)
            S = X'*X
            ops = [i==k ? S : Matrix{ComplexF64}(I,ns[i]+1,ns[i]+1) for i in 1:4]
            @test norm(C'*reduce(kron,reverse(ops))*C - tr(S)/d*I) < 1e-11
        end
    end
end
