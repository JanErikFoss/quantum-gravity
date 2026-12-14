# Standalone finite-lattice replay. All products used in source derivatives
# are bilinear. Adjoint norms are used only to estimate sizes.
using LinearAlgebra, DelimitedFiles, Test

function ring_shift(n)
    F = zeros(Int,n,4)
    F[1:4,:] = I(4)
    for i in 5:n
        F[i,:] = n == 8 ? -F[i-4,:] : F[i-2,:] - F[i-4,:]
    end
    shift = circshift(F,(1,0))[1:4,:]
    @test F*shift == circshift(F,(1,0))
    @test shift^(n÷2) == -I
    @test shift^n == I
    return kron(shift, I(12))
end

function complex_columns(path)
    parts = readdlm(path, Float64)
    k = size(parts,2) ÷ 2
    return complex.(parts[:,1:k], parts[:,k+1:end])
end

function row_theta(a)
    bound(t) = 1 + 2exp(-t)/(-expm1(-3t))
    return min(bound(a), sqrt(pi/a)*bound(pi^2/a))
end

# Cholesky sphere enumeration with a geometric tail on each excluded half-line.
function lattice_points(A, basis, walls, energy)
    R = cholesky(Symmetric(basis' * real(A) * basis)).U
    n = size(R,1)
    u = zeros(Int,n)
    points = Vector{Int}[]
    betas = (0.5,0.45,0.4)
    tails = zeros(3)
    majorant = [prod((row_theta(b*R[k,k]^2) for k in 1:j-1); init=1.0)
                for b in betas, j in 1:n]
    function descend(j, cost)
        if j == 0
            x = basis*u
            all(walls[:,1:end-1]*x .<= walls[:,end]) && push!(points,x)
            return
        end
        center = sum((R[j,k]*u[k] for k in j+1:n); init=0.0)
        h = R[j,j]
        radius = sqrt(max(0.0,energy+1e-10-cost))
        lo = ceil(Int,(-radius-center)/h)
        hi = floor(Int,(radius-center)/h)
        for z in (lo-1, hi+1)
            x = abs(center+h*z)
            for (i,b) in pairs(betas)
                tails[i] += majorant[i,j]*exp(-b*(cost+x^2))/(-expm1(-b*(2x*h+h^2)))
            end
        end
        for z in lo:hi
            u[j] = z
            descend(j-1,cost+(center+h*z)^2)
        end
    end
    descend(n,0.0)
    return hcat(points...), tails
end

function cumulant(A, D, X, tails)
    weights = exp.(-vec(sum(X .* (A*X); dims=1))/2)
    Z = sum(weights)
    p = weights / Z
    values = transpose(D)*X
    Q = values*Diagonal(p)*transpose(values)
    pairs = ((1,1), (1,2), (2,2))
    factors = (1.0,sqrt(2.0),1.0)
    fourth = zeros(ComplexF64,3,3)
    connected = similar(fourth)
    for (a,(i,j)) in enumerate(pairs), (b,(r,s)) in enumerate(pairs)
        k, l = r+2, s+2
        moment = sum(p .* values[i,:] .* values[j,:] .* values[k,:] .* values[l,:])
        wick = Q[i,j]*Q[k,l] + Q[i,k]*Q[j,l] + Q[i,l]*Q[j,k]
        fourth[a,b] = factors[a]*factors[b]*moment
        connected[a,b] = factors[a]*factors[b]*(moment-wick)
    end
    norm2 = opnorm(cholesky(Symmetric(real(A))).L \ D)^2
    mass, second, quartic = tails
    denominator = abs(Z)-mass
    @test denominator > 0
    e2 = (second*norm2/(0.05*exp(1)) + norm(Q)*mass)/denominator
    e4 = (quartic*(2norm2/(0.1*exp(1)))^2 + norm(fourth)*mass)/denominator
    return opnorm(connected), e4 + 3*(2norm(Q)*e2+e2^2)
end

function verify_ring(root,n)
    dir = joinpath(root,string(n))
    load(name) = readdlm(joinpath(dir,name*".tsv"),Int)
    A = complex_columns(joinpath(dir,"precision.tsv"))
    D = complex_columns(joinpath(dir,"drive.tsv"))
    B, W, H = load("basis"), load("walls"), load("incidence")
    stride = only(load("stride"))
    @test stride == (n==8 ? 5495 : 3841)
    T = ring_shift(n)
    @test norm(T'*A*T-A) < 2e-13*norm(A)
    @test all(iseven,H*B) && all(iseven,H*T*B)
    @test all(isinteger, Rational{BigInt}.(B) \ (T*B))
    @test sort(Tuple.(eachrow(W))) == sort(Tuple.(eachrow([W[:,1:end-1]*T W[:,end]])))
    character = cispi(2/n)
    @test norm(T'*D-D*Diagonal([character,character,conj(character),conj(character)])) < 1e-12*norm(D)
    @test abs(character^4-1)>1
    X, tails = lattice_points(A,B,W,104)
    @test size(X,2) == (n==8 ? 193 : 481)
    @test Set(Tuple.(eachcol(T*X))) == Set(Tuple.(eachcol(X)))
    @test Set(Tuple.(eachcol(-X))) == Set(Tuple.(eachcol(X)))
    signal, omitted = cumulant(A,D,X,tails)
    @test signal ≈ (n==8 ? 1.31251779056e-10 : 2.43589886362e-11) rtol=1e-8
    @test omitted ≈ (n==8 ? 3.54697e-15 : 2.31155e-14) rtol=1e-4
    # Primitive source-ball estimates are inputs from the solver log.
    rows = readdlm(joinpath(root,"primitive.tsv"), Float64; skipstart=1)
    for row in eachrow(rows)
        row[1] == n || continue
        _, J, radius, logalias, logwall, unrestricted = row
        @test 0 < radius < 2
        ratio = exp(logwall)/(1-exp(logalias)-exp(logwall))
        upper = 384 * ratio / radius^4 + exp(unrestricted)
        @test logalias < -1e5 && logwall < 0
        @test upper > 0
        if J == 200000
            @test upper ≈ (n==8 ? 3.14e-15 : 3.64e-16) rtol=0.005
            @test (signal-omitted)/upper > 40000
            println(n," sites: signal ",signal,", tail ",omitted,", primitive estimate ",upper)
        else
            @test upper > signal
        end
    end
    @test Set(rows[rows[:,1] .== n,2]) == Set((100000,200000))
end

@testset "Spin lattice replay" begin
    BLAS.set_num_threads(1)
    dir = isempty(ARGS) ? joinpath(@__DIR__,"..","data") : only(ARGS)
    for n in (8,12)
        verify_ring(dir,n)
    end
end
