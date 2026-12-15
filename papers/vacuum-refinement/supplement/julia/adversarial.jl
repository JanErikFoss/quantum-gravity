# Independent finite controls for the manuscript. Standard libraries only.
# No production contraction code or external triangle tables are imported.
using Test, LinearAlgebra

@testset "Odd doubled label, path reversal and reflection" begin
    # Unit quaternions in the fundamental representation. The order of a
    # bivalent metric matters even when all entries and bases are real.
    J = [0 1; -1 0]
    U = Complex{Int}[1 0; 0 1]
    rotations = (U, J, [im 0; 0 -im], [0 im; im 0])
    for A in rotations, B in rotations
        # A = D(p,u), B = D(p,v); incoming path.
        @test transpose(J*A)*J*(J*B) == J*A'*B
        # A = D(u,o), B = D(v,o); outgoing path.
        @test (J*A)*J*transpose(J*B) == J*A*B'
        @test transpose(J*A)*transpose(J)*(J*B) == -J*A'*B
    end
    # Four equal half-spins, two independent intertwiners. Build them
    # directly from bivalent pairings in fixed tensor order x,z,c,b.
    states = collect(Iterators.product(1:2, 1:2, 1:2, 1:2))
    pair1 = vec([J[i,j]*J[k,l] for (i,j,k,l) in states])
    pair2 = vec([J[i,k]*J[j,l] for (i,j,k,l) in states])
    H = hcat(pair1,pair2)
    @test det(H'*H) > 0
    @test kron(J,J,J,J)*H == H
    # Overlap maps from four frame positions into a common ambient space.
    # Take weighted sums at both radial nodes before comparing to G'*G.
    Y = [vcat(U, R)/sqrt(2) for R in rotations]
    D(i,j) = Y[i]'*Y[j]
    p,l,o = 1,2,3
    G(i) = kron(D(o,i),Y[i],D(l,i),D(p,i))*H
    function raw(i,j)
        # Unnormalized bivalent paths, one direct link and no phase fixes.
        x = transpose(J*D(p,i))*J*(J*D(p,j))
        z = transpose(J*D(l,i))*J*(J*D(l,j))
        c = J*D(i,j)
        b = (J*D(i,o))*J*transpose(J*D(j,o))
        H'*kron(b,c,z,x)*H
    end
    for i in 1:4, j in 1:4
        @test raw(i,j) ≈ G(i)'*G(j) atol=1e-13
    end
    weights = [1,2,4,8]
    V = sum(weights[i]*weights[j]*raw(i,j) for i=1:4, j=1:4)
    M = sum(weights[i]*G(i) for i=1:4)
    @test V ≈ M'*M atol=1e-12
    @test eigmin(Hermitian(V)) > 0
    @test eigmax(Hermitian(-V)) < 0 # flip just one bivalent
    # Real bilinear reflection only. With a general complex cell the
    # transpose need not produce a positive matrix.
    @test transpose([im])*[im] == -1
end

@testset "Nonzero rows, maximal directions and cancellation" begin
    K = ones(Int,2,2)
    old = kron(K,K,K)
    u = ones(Int,8) # unique maximizing direction up to scale
    rowP = [1,-1,0,0,0,0,0,0]
    rowH = [0,1,0,0,0,0,0,0]
    @test rowP[1] != 0 && dot(rowP,u) == 0
    @test rowH[1] == 0 && dot(rowH,u) != 0
    @test opnorm(vcat(old,rowP')) ≈ opnorm(old)
    @test opnorm(vcat(old,rowH')) > opnorm(old)
    @test sum([1,-1]) == 0
    # A lower bound for an auxiliary term cannot close an upper recursion.
    # delta=1 and zero errors; e0=e1=0, v0=3, v1=1, e2=1.
    @test 0 <= 3 && 3*1 <= 3+0 && 1 <= 1
    @test 3*1 > 0+0
end

@testset "Exact angular, summation and iteration margins" begin
    # Polynomial identities of the two-axis estimate on rational quaternions.
    for r in (0//1,1//5,2//3,1//1), q in (0//1,1//7,1//2,1//1)
        a,b = (1-r*r)/(1+r*r), 2r/(1+r*r)
        @test a^2+b^2 == 1
        tr2 = (1+q*q)*a*a+2q*b*b
        @test 1-tr2+q*q == (1-q)^2*b*b
    end
    @test 599//1000 - 1//4 - 9//100 == 259//1000
    @test 2*599//1000 - 1//2 - 1//8 - 7//100 == 503//1000
    @test 2*599//1000 - 2*35//1000 - 1//4 - 7//100 == 808//1000
    @test 3*(599//1000 + 7//100) == 2007//1000
    @test 3*79//100 > 2 && 4*258//1000 > 1
    delta = 1//big(10)^12
    rho = 1-delta/6
    @test 3rho^2-rho-(2-delta) == delta/6+delta^2/12 > 0
    # The coarser error exponent 10^-3 would not leave a strict rim margin.
    @test 259//1000-258//1000 > 1//2000
    @test 503//1000*(1-1//10000)-20//10000 > 1//2
    @test 2007//1000*(1-1//10000)-20//10000 > 2
end

@testset "Signed amplitudes before measurement" begin
    a = [1.,-1.] / sqrt(2)
    b = [1.,1.] / sqrt(2)
    pinned = kron(a,b)
    for scale in (0.,1e-5,.1,.3), v in (pinned,-pinned,kron(b,a),[1.,0,0,0])
        full = normalize(pinned+scale*v)
        err = norm(full-pinned)
        @test err <= 2scale+1e-14
        @test sum(abs,abs2.(full)-abs2.(pinned))/2 <= err+1e-14
    end
    # Product probabilities can conceal an entangled sign pattern.
    signed = [1 1;1 -1] ./ 2
    @test abs2.(vec(signed)) ≈ abs2.(pinned)
    @test rank(signed) == 2
end
