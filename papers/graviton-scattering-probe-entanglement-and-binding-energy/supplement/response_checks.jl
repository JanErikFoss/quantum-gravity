# Exact finite identities for the supplementary proofs. Run with Julia 1.12.
using LinearAlgebra, Test

@testset "pair protection" begin
    a = Rational{BigInt}[2,3,5]
    H = diagm(a)
    D = [1 2 3; 2 -1 1]
    w = a ./ 7
    j = H*w
    p = [1,2] - D*w
    k = reverse(a)
    q = [4,-1]
    for s in (-1//99, 0, 1//3, 17)
        B = s * [4 -2; -2 1]
        H1 = H + D'*B*D
        w1 = H1 \ (j-D'*B*p)
        @test w1 == w
        @test dot(k-D'*B*q,w1)-dot(p,B*q) == dot(k,w)
    end
    # External columns coincide, while a shared internal leg can still move.
    eye = Matrix{Rational{Int}}(I,5,5)
    H2, H3 = (diagm([1,1,1,1,t] .// 1) for t in (2,3))
    @test H2 \ eye[:,1:4] == H3 \ eye[:,1:4]
    @test dot(eye[:,5], H2 \ eye[:,5]) != dot(eye[:,5], H3 \ eye[:,5])
end

@testset "margins for relative stationary comparison" begin
    @test 20+2*38+2*21-400 < 0
    @test 2*(38+4)+1 < 86
    @test 590 > 900//2 + 12//5
    @test [900-20-3*204-200,900-20-3*91-590] == [68,17]
    @test [100*n-590*n+900*(n-2)+(n==4 ? 10 : 0) for n=2:4] == [-980,-570,-150]
end

@testset "two independent curvature symbols" begin
    # Strip i from the connections. The contracted first-order traces vanish.
    g = diagm([1,1,1,-1])
    A = diagm([0,1,-1,0])
    B = diagm([1,0,-1,0])
    B[1,3] = B[3,1] = 1
    p = [1,0,0,-1]
    for (b,r) in ((A,[-1,0,0,-1]),(B,[0,1,0,-1]))
        q = p+r
        G(a,k,c,i,j) = g[c,c]*(k[i]*a[c,j]+k[j]*a[c,i]-k[c]*a[i,j])//2
        X(c,i,j) = -sum(g[c,c]*(A[c,d]*G(b,r,d,i,j)+b[c,d]*G(A,p,d,i,j)) for d=1:4)
        R = [-sum(q[c]*X(c,i,j)-q[j]*X(c,i,c) for c=1:4)+
             sum(G(A,p,c,j,d)*G(b,r,d,i,c)+G(b,r,c,j,d)*G(A,p,d,i,c)
                 for c=1:4,d=1:4) for i=1:4,j=1:4]
        @test R == R'
        @test (R-g*(tr(g*R)/2))*g*q == zeros(Int,4)
        e(a,i,j) = (q[4]^2*a[i,j]+q[i]*q[j]*a[4,4]-q[4]*(q[i]*a[4,j]+q[j]*a[4,i]))*(1//2)
        E(a) = [e(a,1,1),e(a,1,2),e(a,1,3),e(a,2,3)]
        W = E(-2R/(q'*g*q))
        if b==A
            @test R == diagm([-1,2,2,-3])
            @test W == [-1,0,0,0]
        else
            N = hcat(E(A*b+b*A), E(diagm([1,1,1,0])*tr(A*b)), E(diagm([0,0,0,1])*tr(A*b)))
            @test W == [-5//4,5//4,-5//2,3//2]
            @test all(iszero,N[4,:])
            @test det(hcat(N,W)) == -3
        end
    end
end

@testset "harmonic primitive and Laplacian in a planar family" begin
    for n=0:12
        a = n+2
        c(k,i) = binomial(k,i)*real(im^i)
        for j=0:n
            @test (a-j)*(a-j-1)*c(a,j) == a*(a-1)*c(n,j)
            @test (a-j)*(a-j-1)*c(a,j)+(j+2)*(j+1)*c(a,j+2) == 0
        end
    end
end
