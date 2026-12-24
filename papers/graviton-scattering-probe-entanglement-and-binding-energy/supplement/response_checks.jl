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

@testset "Removing fixed derivative orders" begin
    for m in 0:10
        t = [1+big(i)//(20*(m+1)) for i in 1:m+1]
        w = [prod((t[j]/(t[j]-t[i]) for j in eachindex(t) if i!=j); init=big(1)//1)
             for i in eachindex(t)]
        for d in 0:m
            @test sum(w .* t.^d) == (d==0)
        end
        @test sum(w .* t.^(m+1)) != 0
        @test sum(w .* (t.^4 .* (3 .+ t.^m)) ./ t.^4) == 3 + (m==0)
    end
end

@testset "Cap phases and growing spectra" begin
    # The open one-form has derivative K. Parallel transport adds sym K.
    for n in 1:7
        K = [i^2 - 2i*j + j for i=1:n,j=1:n]
        S = [i*j + (i==j) for i=1:n,j=1:n]
        B = S + (K-K') .// 2
        @test B-K+(K+K') .// 2 == (B+B') .// 2 == S
    end
    h, D, Q, mu = -14, 1, 37//5, -2//5
    eta = h+D//2
    @test maximum([2h+D+3Q, 2h+2Q, h+3Q/2-mu/2,
                   2h+D//2+3Q/2+Q/2-1//4]) == -27//10
    @test 2h+D+3Q/2 < eta
    @test h-mu/2 < eta
    @test h+3Q/2-mu/2 > eta
    @test eta > -21
    @test h+h//2 == -21
    @test 2h+D < -21
    @test 2h+D//2+Q/2-1//4 < h//2
    @test (h+D)//2 == -13//2
end
@testset "Tangent roots and reflected travel" begin
    # Positive time frequencies and a rational family of incident directions.
    c = fill(big(1)//210,3)
    for k in big(-20):big(20)
        p = [(1-k*k)//(1+k*k), 2k//(1+k*k), 0//1]
        y = p-c
        @test dot(p,p) == 1
        a = 1-dot(c,c)
        other = -dot(y,y)/a
        v = y+other*c
        @test dot(v,v) == other^2
        @test v-other*c == y
        @test other < 0
        @test sum(abs2,p+v/other) < (1//20)^2
        @test (1-other)//210 > 1//500
    end
end

# Leading fourth coefficient after the change to exact motion coordinates.
@testset "Nonlinear owner on a free interior displacement" begin
    for n=1:8, k=1:7
        a = [(i-3)//7 for i=1:n]
        c = [(k+i)//5 for i=1:n]
        p = [(k-i)//3 for i=1:n]
        q = [(i+1)//3 for i=1:n]
        b = 1//(k+3)
        # a,c are currents before adding a clamped cost, p,q the owner jets.
        gauss = dot(a-b*p,c-b*q)/b-b*dot(p,q)
        offset = -dot(a,q)-dot(c,p)
        @test gauss == offset + dot(a,c)/b
        # Uniform motion in a cube of half-width k, using exact second moments.
        flat = offset + (k^2//3)*dot(a,c)
        @test flat-gauss == (k^2//3-inv(b))*dot(a,c)
    end
end
@testset "Powers and an adverse change of covariance" begin
    @test (55+1//2)/6 + 10 < 20
    @test 2*(-42)+55+28 == -1
    @test -71//2-197//4+55+28 == -7//4
    @test -55+8 < -42
    @test -55-2*6 < -197//4
    # An orthogonal pair can acquire a large contraction by cross mixing.
    A=[1//1 1//2; 1//2 1//1]
    @test det(A)>0
    @test dot([1,0],A*[0,1])==1//2
    @test -71+55+28==12
end

# Four-wave term from the centered square of the first correction.
@testset "Even windows and detector covariances" begin
    T = Rational{BigInt}
    I3 = Matrix{T}(I,3,3)
    signs = [T[x,y,z] for x in (-1,1) for y in (-1,1) for z in (-1,1)]
    axes = [s*I3[:,i] for i in 1:3 for s in (-3,3)]
    # Both discrete laws have covariance I. Only the first is a product.
    append!(axes,[zeros(T,3) for i in 1:12])
    mean(f,sample) = sum(f,sample)/length(sample)
    function pair_term(points,l,m)
        # The deterministic cubic times the linear term must drop out.
        a(u,v,x) = u^2*dot(l,x)+v^2*dot(m,x)+u^2*v+3v
        function correction(u,v)
            avg = mean(x->a(u,v,x),points)
            mean(x->(a(u,v,x)-avg)^2,points)/2
        end
        correction(1,1)-correction(1,0)-correction(0,1)+correction(0,0)
    end
    @test mean(x->x[1]^4,signs) != mean(x->x[1]^4,axes)
    for k in 1:5
        B = T[1 k 0; 0 1 2; 0 0 1]
        C = B*B'
        l,m = T[1,2,k],T[k,-1,3]
        for law in (signs,axes)
            points = [B*x for x in law]
            @test iszero(sum(points))
            @test mean(x->x*x',points) == C
            @test pair_term(points,l,m) == dot(l,C*m)
            @test pair_term(points,l,m)-dot(l,m) == dot(l,(C-I3)*m)
        end
        # Reading F*w and minimum lift W/F. Use a nonsymmetric F.
        F = T[1 k; 0 2]
        S = F'*F
        @test inv(F)'*S*inv(F) == I
        @test inv(F)*S*inv(F)' != I
        R = T[1 2 0; -k 3 1]
        for t in (-2,1)
            z = 3+im*t
            mix = (z-conj(z))*S*R/2
            schur = 3R'*S*R-transpose(mix)*((3S)\mix)
            @test schur == (3+t^2//3)*(F*R)'*(F*R)
            @test schur != 3R'*S*R-mix'*((3S)\mix)
        end
    end
    # Two detector components, then their harmonic complement.
    p = [-71//2,-197//4,-42]
    q = p[[2,1,3]]
    cap = [55 42 97//2; 42 55 97//2; 97//2 97//2 55]
    for d in (0,1//2,99//100)
        powers = [28+p[i]+cap[i,j]+d+q[j] for i in 1:3,j in 1:3]
        @test maximum(powers) == -1+d
        @test powers[1,1] == powers[2,2] == -7//4+d
        @test powers[1,2] == powers[1,3] == powers[3,2] == -1+d
    end
    @test 28+p[1]+55+q[2] == 12
    @test 28+p[1]+55+q[3] == 11//2
end

# Fixed-band selection. These are finite algebraic controls at exact precision.
@testset "Delayed preparations on two histories" begin
    T = Complex{Rational{BigInt}}
    for m in 1:4
        I1 = Matrix{T}(I,m,m)
        I2 = Matrix{T}(I,2m,2m)
        Z = zeros(T,m,m)
        omega = [Z -I1; I1 Z]/2
        q = [I1; im*I1]
        E = [im*q zero(q); zero(q) -im*conj(q)]/2
        Sigma = [Z I1; I1 Z]
        for k in 1:3
            # The positive loss on differences need not respect quadratures.
            b = T[(i+2*j+k*i*j)//17 for i=1:2m, j=1:2m]
            R = b'*b + k*I2/7
            H = [I2/4+R -R+im*omega/2; -R-im*omega/2 I2/4+R]
            @test transpose(E)*(H\E) == Sigma
            K = T[(i+j+im*(i*j-k))//(24*m^2) for i=1:m, j=1:m]
            D = Diagonal(T[(T(3+4im)/5)^(j+k) for j=1:m])
            W = D*K*D
            for A in (K,W), B in (K,W)
                tilt = [A Z; Z conj(B)]
                changed = H-E*tilt*transpose(E)
                @test det(changed)/det(H) == det(I1-B'*A)
                @test transpose(E)*(changed\E) == (I2-Sigma*tilt)\Sigma
            end
            gap = W-K
            lhs = (I1-K'*W)*inv(I1-W'*W)*(I1-W'*K)
            rhs = I1-K'*K + gap'*inv(I1-W*W')*gap
            @test lhs == rhs
            visibility4 = det(I1-K'*K)*det(I1-W'*W)/abs2(det(I1-K'*W))
            @test isreal(visibility4) && 0 < real(visibility4) <= inv(1+sum(abs2,gap))
            # Sum the excess for a pair of quarter-cycle labels, cancel the
            # anomalous terms, then compare against the positive occupation.
            tilt = [K Z; Z conj(K)]
            response = tilt*inv(I2-Sigma*tilt)
            N = K*K' * inv(I1-K*K')
            a = T[(j+im*k)//(2*m) for j=1:m]
            excess(x) = transpose([conj(x);x])*response*[conj(x);x]
            @test excess(a)+excess(im*a) == 4*dot(a,N*a)
            @test real(dot(a,N*a)) >= sum(abs2,K'*a)
        end
    end
end

@testset "Delay and resonance controls" begin
    T = Complex{Rational{BigInt}}
    # Four discrete translates. The sum is the frame operator on four bins.
    a = T[1,2im,-3,4-im]/6
    U = Diagonal(T[1,im,-1,-im])
    B = hcat([U^j*a for j=0:3]...)
    @test B*B' == 4*Diagonal(abs2.(a))
    for n in 1:6
        z = T(n+im)/T(n-im)
        w = T(2*n+im)/T(2*n-im)
        g = n//(2*n+1)
        K = T[0 g;g 0]
        D = Diagonal(T[z,conj(z)])
        @test D*K*D == K
        @test K*K' == g^2*I
        @test sum(abs2,D*K*D-K) == 0
        D2 = Diagonal(T[z,w])
        @test sum(abs2,D2*K*D2-K) == abs2(z*w-1)*2*g^2 > 0
        # A pair of alternating phases has zero coarse anomalous term.
        pair = Diagonal(T[g,-g])
        u = T[1,1]
        @test dot(u,pair*u) == 0
        @test dot(u,pair*pair'*u) == 2*g^2
    end
end

@testset "Coherent combinations and mixed occupation" begin
    T = Complex{Rational{BigInt}}
    # A and B are two different incident lists. The rectangular pairing
    # maps A coordinates to B coordinates without a shared orthogonal basis.
    for m=1:3, n=1:3, k=1:2
        K = T[(i+j+im*(k-i*j))//(20*m^2) for i=1:m, j=1:m]
        H = T[(i*j-k+im*(i+j))//(20*n^2) for i=1:n, j=1:n]
        C = T[(i+j+im*k)//(10*m*n) for i=1:n, j=1:m]
        x = T[(k+im*i)//(4*m) for i=1:m]
        y = T[(i-im*k)//(5*n) for i=1:n]
        R = [K zeros(T,m,n); zeros(T,n,m) conj(H)]
        S = [zero(K) transpose(C); C zero(H)]
        W = R*inv(I-S*R)
        a,b = [conj(x);y], [-im*conj(x);im*y]
        d = transpose(a)*W*a+transpose(b)*W*b
        # The extra ket column creates the tested label before a second
        # ket insertion. Direct Gaussian inversion tests the bra orientation.
        E = hcat(C,y)
        S1 = [zeros(T,m+1,m+1) transpose(E); E zero(H)]
        R1 = zeros(T,m+n+1,m+n+1)
        R1[1:m,1:m] = K
        R1[m+2:end,m+2:end] = conj(H)
        G = (I-S1*R1)\S1
        @test d == 4*transpose(G[m+1,1:m])*K*conj(x)
        @test d == 4*transpose(conj(x))*K*transpose(C)*conj(H)*((I-C*K*transpose(C)*conj(H))\y)
    end
    # One delayed partner can be close, while the others must be distant.
    for n=1:8
        phases = [T(n+im*k)/T(n-im*k) for k=0:6]
        g2 = minimum(abs2(x-y) for x=phases, y=phases if x!=y)
        for p in (T(0), T(1), phases[3], (phases[1]+phases[2])/2)
            @test count(z -> 4abs2(p-z)<g2, phases) <= 1
        end
    end
end

@testset "Infinitesimal counting visibility" begin
    T = Complex{Rational{BigInt}}
    for m=1:4, k=1:3, s in (-1,1)
        J = Matrix{T}(I,m,m)
        Z = zero(J)
        K = T[(i+j+im*(k-i*j))//(20*m^2) for i=1:m, j=1:m]
        omega = Diagonal(T.(1:m))
        tangent = im*s*(omega*K+K*omega)
        # Compute the connected contraction of the two quadratic marks.
        E = [im*J Z; -J Z; Z -im*J; Z -J]/2
        skew = [Z -J; J Z]/2
        loss = Diagonal(T.(1:2m))
        H = [loss+one(T)*I/4 -loss+im*skew/2; -loss-im*skew/2 loss+one(T)*I/4]
        G = inv(H-E*[K Z; Z conj(K)]*transpose(E))
        dplus = E*[tangent Z; Z Z]*transpose(E)
        dminus = E*[Z Z; Z conj(tangent)]*transpose(E)
        speed2 = tr(G*dminus*G*dplus)/2
        predicted = tr(inv(J-K'*K)*tangent'*inv(J-K*K')*tangent)/2
        @test speed2 == predicted
        @test isreal(speed2) && real(speed2) >= 2*sum(abs2,K)
        @test real(speed2) <= 2*m^2*sum(abs2,K)/(1-sum(abs2,K))^2
    end
end

@testset "Clock covariance on unequal times" begin
    # Rational unit phases give exact rotations, without a floating tolerance.
    T = Complex{Rational{BigInt}}
    sigma(a,b) = imag(dot(a,b))
    for n in 1:4, k in 1:4, s in (-1,1)
        z = T(k+im*s)/T(k-im*s)
        U = Diagonal([z^j for j=1:n])
        a = T[(k+im*j)//3 for j=1:n]
        b = T[(j+im*s)//7 for j=1:n]
        d = T[(s*k+im*j^2)//5 for j=1:n]
        t, u = 1, 3
        p, q, V = U^(-t)*d, U^(-u)*d, U^(u-t)
        @test a+p-V*(b+q) == a-V*b
        @test sigma(p,a)-sigma(q,b)+sigma(a+p,V*(b+q)) == sigma(a,V*b)
        @test U^(t+u) == U^t*U^u
    end
    # Fold an energy into a nonnegative tick spectrum. Half ticks detect
    # an odd winding. A common upward shift preserves every ray.
    for m=2:8, n=1:m
        E = -n
        @test mod(E,m)-E == m
        @test mod(E,m) != mod(E,2m)
        @test max(E+m,0)-max(m,0) == E
    end
end

@testset "Energy lowering and finite-mode number" begin
    # Work on unnormalized ladder vectors. The derivative has coefficient j.
    for m in 1:4, n in 0:7
        levels = [0,2,5,7]
        occ = [mod(n+j,4) for j=1:m]
        frequencies = [2*j+1 for j=1:m]
        energy = levels[mod1(n+1,4)]+dot(occ,frequencies)
        for j=1:m
            occ[j] == 0 && continue
            after = copy(occ)
            after[j] -= 1
            weight(x) = max(0, 9-x)
            lower = levels[mod1(n+1,4)]+dot(after,frequencies)
            @test occ[j]*weight(energy) == occ[j]*weight(lower+frequencies[j])
            @test energy-lower >= minimum(frequencies)
        end
        # Direct ordered lowering, compared to the falling factorial.
        counts = Dict(Tuple(occ)=>1)
        for step in 1:(sum(occ)+1)
            nxt = empty(counts)
            for (state,mult) in counts, j=1:m
                state[j] == 0 && continue
                key = Base.setindex(state,state[j]-1,j)
                nxt[key] = get(nxt,key,0)+mult*state[j]
            end
            counts = nxt
            @test sum(values(counts);init=0) == factorial(step)*binomial(sum(occ),step)
        end
    end
end

@testset "Gaussian average of a bounded phase reading" begin
    # The radial density after the vacuum factor is exp(-x/b). Integrate
    # the diagonal displacement polynomial term by term, including the tilt.
    for n=0:13, z in (big(0)//1, big(1)//4, big(3)//5, big(15)//16)
        v = 2*(1-z)/(1+z)
        b = v/(1+v/2)
        val = sum((-1)^j*binomial(n,j)*b^j for j=0:n)/(1+v/2)
        @test 2*val/(1+z) == z^n
        @test 1-z^n <= n*(1-z)
    end
    # A two-sector mixture escapes with a fixed nonzero probability.
    for m in 1:10, p in (1//7,2//3,1//1)
        mu = p*m
        second = p*m^2
        @test p >= (mu/2)^2/second
        @test (1-p)+p*(big(1)//2)^m <= 1-p/2
    end
end

@testset "Material clock and laboratory pulses" begin
    # Gaussian log on the two histories. The minus sign belongs to the bra
    # source. The Gaussian uses a bilinear transpose.
    K = Complex{Rational{BigInt}}[1 im; -im 1]
    S = [3 1; 1 4] + im*[1 2; 2 -1]
    Hinv = [S K; transpose(K) conj.(S)]
    function gaussian(x, y)
        v = [-x; y]
        -sum(v .* (Hinv*v))/2
    end
    mix(f) = f(1,1)-f(1,0)-f(0,1)+f(0,0)
    a, b = [1,2], [3,-1]
    for weights in ([1//1], [3//5,-4//5], fill(1//3,9)), j in -3:3
        m, n = [j,1-j], [2j+1,j-4]
        phase(s,t) = sum(gaussian(m+w*s*a,n+w*t*b) for w in weights)
        # A cubic bracket can include a large one-arm term. After taking
        # the mixed difference each surviving monomial costs at least w^2.
        correction(s,t) = sum((j+w*(s-2t))^3 for w in weights)
        @test mix(phase) == dot(a,K*b)
        @test mix(phase) != dot(b,K*a)
        @test mix(correction) == -12j + 6*sum(weights.^3)
    end
    @test 1400 - (2000 + 24//5)/2 == 1988//5
    @test 2800 - (2000 + 24//5) == 3976//5

    # The identity and a translated ket have different real mixed exponents
    # for each nonresonant oscillator. Use exact unit complex rotations.
    for j in 2:9
        z = (j^2-1+2j*im)//(j^2+1)
        @test abs2(z) == 1
        @test 1-real(z) == abs2(1-z)/2 > 0
        @test real(conj(z)*z) == 1
    end
end

@testset "Separated material terms and a singular comparison" begin
    # After removing the common Gaussian, subtract the zero column.
    # Use a null vector of the finite difference table and nonzero
    # rational stand-ins for the translated diagonal entries.
    for m in 2:8
        row = Rational{BigInt}.(1:m)
        A = hcat((row.^j for j in 0:m-2)...)
        B = transpose(A) .+ 1
        c = row[1:m-1]
        Q = A * hcat(c, B)
        D = Q[:,2:end] .- Q[:,1]
        x = [(-1)^j * binomial(m-1,j) for j in 0:m-1]
        target = Diagonal(row ./ (m+1))
        @test D == A*(B .- c)
        @test D*x == zeros(Int,m)
        @test sum(abs2,(target-D)*x) >= sum(abs2,x)//(m+1)^2 > 0
        # An O(u) unseparated contribution survives a gain of 1/u.
        for u in (1//3, 1//100, big(1)//big(10)^25)
            mixed = (1-u)*D + u*target
            @test (mixed - (1-u)*D)/u == target
        end
    end
end

@testset "common displacement, pooled orders and integer rim settings" begin
    # A transverse variable x and r common coordinates d have w± = d ± A*x.
    # Integrate d by Schur elimination and compare to the full determinants.
    for r in 1:4
        A = Rational{BigInt}[i//(i+j) for i in 1:r, j in 1:2]
        Id = Matrix{Rational{BigInt}}(I, r, r)
        H = Rational{BigInt}[3 1; 1 2]
        Hp = [zeros(eltype(A),r,r+2); zeros(eltype(A),2,r) H]
        Wp, Wm = [Id A], [Id -A]
        for b in (1//7,1//47)
            mixed = Hp + b * Wp' * Wp
            both = mixed + b * Wm' * Wm
            @test det(mixed) == b^r * det(H)
            @test det(both) == (2b)^r * det(H + 2b*A'*A)
            @test det(both)/det(mixed) >= 2^r
        end
    end

    # For zero conditional means K4 = mean(conditional K4) + three
    # covariances. The mixing products carry no complex conjugation.
    splits = ((1,2),(3,4),(5,6))
    B = Complex{Rational{BigInt}}[1+im 2 3 4 0 2; 2 1-im 3+im -2 1 7; 0 1 -1 2im 3 0]
    D = reverse(B,dims=2)
    p = Rational{BigInt}[1,2,4] ./ 7
    ell = Rational{BigInt}[2,-3,4]
    Q = Rational{BigInt}[2,5,-2]
    mean0(x) = sum(p .* x)
    centered(x) = x .- mean0(x)
    V = sum(mean0(centered(B[:,i]).*centered(B[:,j])) for (i,j) in splits)
    H2 = mean0(Q) + sum(mean0(centered(D[:,i]).*centered(B[:,j]) +
                                      centered(B[:,i]).*centered(D[:,j]) +
                                      centered(ell).*centered(B[:,i]).*centered(B[:,j]))
                          for (i,j) in splits)
    @test !isreal(V)
    # Compute the numerator of the ordinary fourth times the squared
    # empty mass at x=1/J. Recover its linear jet by exact interpolation.
    function numerator(x)
        pair = B .+ x .* D
        mass = p .* (1 .+ x .* ell)
        avg(z) = sum(mass .* z)
        m4 = x .* Q + sum(pair[:,i].*pair[:,j] for (i,j) in splits)
        sum(mass)*avg(m4) - sum(avg(pair[:,i])*avg(pair[:,j]) for (i,j) in splits)
    end
    grid = Rational{BigInt}[0,1//31,2//31,3//31,4//31]
    coeff = [x^k for x in grid, k in 0:4] \ numerator.(grid)
    @test coeff[1] == V
    @test coeff[2] - 2mean0(ell)*coeff[1] == H2
    @test numerator(1//13) == sum(c*(1//13)^(i-1) for (i,c) in enumerate(coeff))

    function rimlaw(a,m,v)
        t = m-a
        return ((v+t^2-t)/2,1-v-t^2,(v+t^2+t)/2)
    end
    for a in (-1//2,-1//7,0//1,1//2), m in (-1//4,0//1,1//4), v in (1//3,2//5)
        law = rimlaw(a,m,v)
        @test minimum(law) >= 0 && sum(law) == 1
        @test sum(law[i+2]*(i+a) for i in -1:1) == m
        @test sum(law[i+2]*(i+a-m)^2 for i in -1:1) == v
    end
    poly(q) = 4 + 7q[1] - 8q[2] + 9q[1]^2 + 2im*q[1]*q[2] - q[2]^2
    a1,a2 = (1//2,-1//3), (0//1,1//3)
    function setting(J,a,m,v)
        u,w = rimlaw.(a,m,v)
        sum(u[i+2]*w[j+2]*(J*V+poly(a .+ (i,j))) for i in -1:1,j in -1:1)
    end
    function corrected(J,a,m)
        6setting(J,a,m,1//3)-5setting(J,a,m,2//5)
    end
    for m in ((0//1,0//1),(-1//4,1//4),(1//7,1//8))
        @test corrected(14,a2,m) == 14V + poly(m)
        @test corrected(14,a2,m) - corrected(7,a1,m) == 7V
        @test setting(14,a2,m,1//3)-setting(7,a1,m,1//3) == 7V
    end
    @test 7V + poly(a2)-poly(a1) != 7V
    @test 20 + 3*364 + 500 < 2000 && 43 + 300 + 364 + 500 < 2000
    @test 20 + 3*90 + 1500 < 2000 && 43 + 300 + 90 + 1500 < 2000
    @test 4010 + 4*130 < 4*1500 && 4000 + 4*130 - 2*1500 == 1520
    @test 15 - 55//3 < 0 && 2000 - 10 - 55//6 > 0
end

# Independent face shifts. Inputs are separately normalized S, not amplitudes.
function rim_prediction(x, q, a, b, lower, upper, shifted)
    axes(q) == axes(a) == axes(b) == axes(shifted) || throw(DimensionMismatch())
    y = 2-x
    z = x-1
    correction = sum((q[i]-y*a[i]-z*b[i])*(shifted[i]-lower) for i in eachindex(q))
    y*lower + z*upper + correction
end

@testset "Unrestricted rim types from one extra shift per face" begin
    T = Rational{BigInt}
    for n in 1:6
        e = Matrix{T}(I,n,n)
        a = T[(-1)^i*i//(2n) for i in 1:n]
        b = 2a-round.(Int,2a)
        # A bilinear polynomial with complex mixed and diagonal terms.
        L = [(1+im*i)*(big(1)//(n+i)) for i in 1:n]
        H = [(i+j+im*i*j)*(big(1)//(n+i+j)) for i in 1:n,j in 1:n]
        Q(v) = transpose(v)*H*v
        affine(x,v) = 4im + x*(2-im) + transpose(L)*v
        S(x,v) = affine(x,v) + Q(v)
        D = [S(1,a+e[:,i])-S(1,a) for i in 1:n]
        @test D-L == 2H*a+diag(H)
        @test 2S(1,a)-S(2,2a) == 4im-2Q(a)
        signs = [T[s...] for s in Iterators.product(ntuple(_->(-1,1),n)...)]
        for v in signs
            # Extract the full weighted diagonal without summing n error bounds.
            cross = sum(transpose(u.*v)*H*u for u in signs)/length(signs)
            @test cross == transpose(v)*diag(H)
            @test transpose(v)*(D-L) == (Q(a+v)-Q(a-v))/2+cross
            x = 7//5
            q = v+a/3
            predict(f) = rim_prediction(x,q,a,b,f(1,a),f(2,b),[f(1,a+e[:,i]) for i in 1:n])
            @test predict(affine) == affine(x,q)
            r = q-(2-x)*a-(x-1)*b
            @test predict(S)-S(x,q) == (2-x)*Q(a)+(x-1)*Q(b)+transpose(r)*(D-L)-Q(q)
        end
        # Each shift tends to zero, yet the simultaneous shift has unit effect.
        @test sum(fill(1//n,n)) == 1
    end
    @test 4010+520-6000+10 == -1460
    @test_throws DimensionMismatch rim_prediction(1,[1],[1],[1],0,0,[1,2])
end

@testset "one exit efficiency and the normalized fourth" begin
    # Two possible records, only the singleton ket derivatives nonzero.
    # The first three contractions vanish, while the fourth survives.
    a = [1//2,-1//2]
    K = [-6*a[i]*a[j]*a[k]*a[l] for i in 1:2,j in 1:2,k in 1:2,l in 1:2]
    @test sum(abs,K) == 6
    @test all(iszero,sum(K,dims=4))
    for n in (2,7,31)
        w = [1+1//n,1-1//n] ./ (1+1//n)
        denom = sum(w)/2
        @test 1 >= maximum(w) >= minimum(w) > 0
        @test -6n^4*(sum(a.*w)/denom)^4 == -6
        @test n^4*sum(K[I]*prod(w[i] for i in Tuple(I)) for I in CartesianIndices(K))/denom^4 == -6
    end
end

@testset "Exit area rank and the two-pole lift" begin
    # Squared areas on the cone over the tetrahedral sphere. Use mesh units.
    function triangle_rows(X, signature)
        metric = Diagonal(signature)
        row = zeros(eltype(X),10,20)
        r = 0
        for i in 1:3, j in i+1:4, k in j+1:5
            r += 1
            a = X[:,j]-X[:,i]
            b = X[:,k]-X[:,i]
            u, v = metric*a, metric*b
            # Derivatives of half the 2 by 2 Gram determinant.
            da = dot(b,v)*u-dot(a,v)*v
            db = dot(a,u)*v-dot(a,v)*u
            row[r,4j-3:4j] = da
            row[r,4k-3:4k] = db
            row[r,4i-3:4i] = -da-db
        end
        row
    end
    Q = Rational{BigInt}
    X = Q[0 1 0 0 1//4; 0 0 1 0 1//4; 0 0 0 1 1//4; 0 0 0 0 1//100]
    g = [1,1,1,-1]
    A = triangle_rows(X,g)
    @test det(A*transpose(A)) > 0
    for i in 1:4
        @test iszero(A*repeat(Matrix{Int}(I,4,4)[:,i],5))
    end
    # The five tetrahedral facets are spacelike.
    for i in 1:5
        cols = setdiff(1:5,i)
        edges = X[:,cols[2:4]] .- X[:,cols[1]]
        H = transpose(edges)*Diagonal(g)*edges
        @test all(det(H[1:k,1:k])>0 for k in 1:3)
    end
    for i in 1:3, j in i+1:4
        K = zeros(Int,4,4)
        K[i,j],K[j,i] = g[i],-g[j]
        @test iszero(A*vec(K*X))
    end
    X[4,5] = 0
    @test !iszero(A[:,20])
    @test iszero(triangle_rows(X,g)[:,20])

    # Cumulative-coordinate projection of the whole sorted parent onto
    # the future facet. Check projected edges and the change of f/(p+f).
    for M in 1:7
        visits = Dict{NTuple{3,Int},Int}()
        valid = true
        for l in 0:M, k in 0:l, j in 0:k, i in 0:j
            a = (i,j,k,l)
            visits[(i,j,k)] = get(visits,(i,j,k),0)+1
            w(x) = x[3]==M ? 0//1 : (M-x[4])//(M-x[3])
            valid &= (l!=M || iszero(w(a))) && (l!=k || k==M || isone(w(a)))
            for u in 1:15
                b = ntuple(t->a[t]+((u>>(t-1))&1),4)
                issorted(b) && b[4]<=M || continue
                proj(x) = (x[1],x[2],x[3],x[3])
                valid &= all(d->d in (0,1),proj(b).-proj(a))
                valid &= (1+M-k)*abs(w(a)-w(b))<=2
            end
        end
        @test valid
        @test all(n==M-k+1 for ((i,j,k),n) in visits)
    end
    @test (3//2)*5 < 8
end

@testset "Nearest spin scales and coherent rounding errors" begin
    # A fixed rational palette has periodic errors under ties to even.
    a = [1//2,2//3,1//2]
    q(j) = round.(Int,j.*a) .- j.*a
    B(u) = 2 + 3im + 4u[1] - im*u[2]*u[3]
    for N in (120,1000,10000)
        s(j) = (j//N)*(3+2im)+B(q(j))
        for j in N:N+11
            @test q(j+12)==q(j)
            @test s(j+12)-s(j)==(12//N)*(3+2im)
        end
        # Dropping the fixed-palette condition can hide the entire slope.
        @test all(j//N + 5*(round(Int,j*(1+1//(5N)))-j*(1+1//(5N)))==0
                  for j in N:2N)
    end
end

@testset "distinguishing the two exit spin laws" begin
    # Left inversion acts on observed rows only. The derivative on
    # regular coordinates can be arbitrary, including a component
    # outside the image of the common displacement.
    for r in 1:4
        T = Rational{BigInt}
        d = Matrix{T}(I,r,r)
        C = [d; ones(T,1,r)]
        Z = inv(C'*C)*C'
        D = T[i//(i+k) for i in 1:r+1, k in 1:2]
        W = Z*[C D]
        @test Z*C == d
        @test C*Z*D != D
        @test W == [d Z*D]
        H = Complex{T}[2+im 1-im; 1-im 3-im]
        raw = [zeros(T,r,r+2); zeros(T,2,r) H]
        for t in (1//7,1//113)
            measured = raw+t*W'*W
            @test det(measured) == t^r * det(H)
            @test inv(measured)[r+1:end,r+1:end] == inv(H)
        end
    end
    @test 2*8-92 == -76
    @test 320-92 > 201
    @test 92+2*8 < 165
    @test (55//3+100-92)/2 == 79//6
    @test 15+50-76 == -11
end

@testset "two delay protocols" begin
    # (ket mass, bra mass, common wave, weight). In the split list
    # the wave column is in units of sqrt(3), kept symbolic below.
    matched = [(n^2,n^2,n^3,(-1)^n*binomial(6,n)) for n in 0:6]
    split = [(0,0,0,-2)]
    for (j,w) in enumerate((3,-3,1))
        push!(split,(j,0,1,w),(0,j,-1,w))
    end
    moment(plan,p,q,r) = sum(w*x^p*y^q*u^r for (x,y,u,w) in plan)
    for (plan,N,scale2) in ((matched,720,1),(split,6,3))
        for (p,q,r) in ((0,0,0),(1,0,0),(0,1,0),(0,0,1),
                        (2,0,0),(0,2,0),(1,1,0),(1,0,1),(0,1,1))
            @test moment(plan,p,q,r)==0
        end
        @test scale2*moment(plan,0,0,2)==N
        @test moment(plan,3,0,0)==moment(plan,0,3,0)==N
        for p in (1,2)
            @test moment(plan,p,3-p,0)==(plan===matched ? N : 0)
        end
    end

    # Coherent labels alpha(u)=d*u+i*sign*d^3*u^2, delta=d^4.
    # Distinct mass windows with linear gains 2 and 1.
    for d in (1//big(3),1//big(7))
        alpha(u,s) = d*u+im*s*d^3*u^2
        loggram(x,y,s) = conj(alpha(y,s))*alpha(x,s) -
                         (abs2(alpha(x,s))+abs2(alpha(y,s)))/2
        oddpart(x,y) = imag(loggram(x,y,1)-loggram(x,y,-1))/(2*d^4)
        @test all(loggram(j,0,1)==loggram(j,0,-1) for j in 1:3)
        @test all(loggram(0,j,1)==loggram(0,j,-1) for j in 1:3)
        for (plan,N,target) in ((matched,720,2),(split,6,0))
            @test sum(w*oddpart(2*x,y) for (x,y,_,w) in plan)==N*target
        end
    end
end

# Vacuum row of the outcome matrix in a four-dimensional code.  Use
# rational positive roots and complex vectors, including singular effects.
@testset "Vacuum moments and classical feedback" begin
    Qf = Rational{BigInt}
    Cf = Complex{Qf}
    for n in 1:6
        u, v = Qf(n^2-1,n^2+1), Qf(2n,n^2+1)
        roots = (Qf[u,v,0,1], Qf[v,u,1,0])
        @test sum(r.^2 for r in roots) == ones(Qf,4)
        spread(r) = maximum(r)-minimum(r)
        cost(r) = sum(abs2, r .- sum(r)/4)
        q = sum(cost,roots)/4
        @test sum(spread(r)^2 for r in roots)/2 <= 4q
        w = Cf[2,im,-1,3im]/n
        for z in (Cf[1,im,1,-im]/2, Cf[0,0,1,0])
            weights = Cf[1+im,n^4-im]
            residual = zero(Cf)
            second = zero(Qf)
            for (r,f) in zip(roots,weights)
                x = r.^2 .* z
                t = real(dot(z,x))
                variance = sum(abs2,x-t*z)
                @test variance <= (maximum(r)^2-t)*(t-minimum(r)^2)
                @test variance <= t*spread(r)^2 <= 2t*cost(r)
                residual += f*dot(x-t*z,w)
                second += abs2(f)*t
            end
            @test abs2(residual) <= 8q*second*sum(abs2,w)
        end
        # For two outcomes with two exchanged eigenvalues the polar
        # decoder loses precisely the off-diagonal multiplier 1-2uv.
        @test (u-v)^2 == 1-2u*v
        @test (u-v)^2 == 2*(1-(u+v)^2/2)
    end
end

# Histories with common output interfere. Each column is one history.
@testset "A coherent reference for the four-wave coefficient" begin
    Qr = Rational{BigInt}
    Cr = Complex{Qr}
    for n in 1:5
        w = Cr[1 -1+im*(1//n) 2im; im 1 -im]
        # Two incident tags and two complex controls inside the unit disk.
        D = Qr(11+n)
        x = Cr[1 im -2; 3 -im n] ./ D
        a = Cr[3//5 0 (4//5)*im; -(4//5)*im 3//5 -9//41]
        b = Qr[4//5 1 3//5; 3//5 4//5 40//41]
        @test abs2.(a)+b.^2 == ones(Qr,2,3)
        v = vcat(x,a)
        # Both probes start with equal reference and active amplitudes.
        # Omit their common 1/2 from all output vectors.
        gate = (i,r,h) -> r==0 ? one(Cr) : r==1 ? a[i,h] : b[i,h]
        Y = hcat((w * [prod(x[i,h] for i in 1:2 if !iszero(t & (1<<(i-1))); init=one(Cr)) *
                        gate(1,r,h)*gate(2,s,h) for h in 1:3]
                  for s in 0:2 for r in 0:2 for t in 0:3)...)
        Z = sum(abs2,Y)
        rho = transpose(Y' * Y) / Z
        @test tr(rho)==1 && ishermitian(rho)
        @test size(rho)==(36,36)
        ref = w*ones(Cr,3)
        @test rho[1,1] == sum(abs2,ref)/Z
        W = (h,k) -> prod(1+x[i,h]*conj(x[i,k]) for i in 1:2) *
                     prod(1+a[i,h]*conj(a[i,k])+b[i,h]*b[i,k] for i in 1:2)/4
        @test Z/4 == sum(dot(w[:,k],w[:,h])*W(h,k) for h in 1:3, k in 1:3)
        # Reference-column data versus unscaled insertions before summation.
        direct = Cr[]
        observed = Cr[]
        for mask in 0:15
            row = 1+(mask & 7)+12*(mask>>3)
            m = [prod(D*v[i,h] for i in 1:4 if !iszero(mask & (1<<(i-1))); init=one(Cr)) for h in 1:3]
            push!(direct, dot(ref,w*m)/sum(abs2,ref))
            push!(observed, rho[row,1]/rho[1,1])
            @test direct[end] == D^count_ones(mask)*observed[end]
        end
        # Cumulants from the block containing the first label, compared
        # with the alternating logarithm in four square-zero variables.
        connected = Cr[0]
        for m in 1:15
            part = sum(connected[k+1]*direct[1+m-k] for k in 1:m-1
                       if (k&m)==k && !iszero(k&(m & -m)); init=zero(Cr))
            push!(connected,direct[m+1]-part)
        end
        @test !iszero(imag(connected[16]))
        u = copy(observed)
        u[1] = 0
        power = copy(u)
        fourth = zero(Cr)
        for j in 1:4
            fourth += (-1)^(j+1)*power[16]/j
            power = [sum(power[1+k]*u[1+m-k] for k in 0:m if (k&m)==k) for m in 0:15]
        end
        @test D^4*fourth == connected[16]
        # Bounded history controls alone allow the reference probability
        # to vanish. Two opposite signals and nearly cancelling amplitudes.
        d = Qr(1,n+1)
        r = [d, (2-d)*3/5, d*4/5]
        @test r[1]^2/sum(abs2,r) <= 2*d^2
    end
end

@testset "Incident loss and the position interpolation tail" begin
    mu = 93//4
    for n in 9:13, line in 0:1, a in 0:2, b in 0:2
        # a incident and b late legs changed, with an optional internal line.
        base = 193-(2+line)*mu
        power = base-(n-a-b-line)*mu-a*mu/2
        @test power <= 193-(n-1)*mu
        @test (power==193-(n-1)*mu) == (a==b==2)
    end
    @test 193-9mu == -65//4 && 193-8mu==7
    # Extrapolate on rational nodes independently of the extrema formula.
    nodes = Rational{BigInt}.(1:10)
    weights = [prod(y/(y-x) for y in nodes if y!=x) for x in nodes]
    for j in 0:9
        @test sum(weights .* nodes.^j)==(j==0)
    end
    @test sum(weights .* nodes.^10) == -prod(nodes)
    c = (big(10)//9)^9
    @test (c+inv(c))/2 < 149//100
end

@testset "All three exterior exchanges" begin
    # The constant and linear terms have different multiplicities.
    # Keep the oblique projection when completing the exchange square.
    Qx = Rational{BigInt}
    Cx = Complex{Qx}
    pair(x,y) = transpose(x)*y
    for m in (-2,1,3), h in (1//2,1//5)
        E = Cx[1 0; 0 1; m 1]
        H = Diagonal(Cx[2+im,3,0])
        R = E*Diagonal(Cx[inv(Cx(2+im)),1//3])*transpose(E)
        P = I-R*H
        k = E*Cx[1,-im]
        g = Cx[im,m,1]
        J = h*g + H*k
        d,r = Cx[2,m,4],Cx[1,im,-1]
        B = Cx[3,1-im,m]
        err = B-H*r
        @test H*R*H==H && iszero(P*k)
        @test pair(J,R*J)==h^2*pair(g,R*g)+pair(k,2J-H*k)
        @test pair(J,R*B)==pair(k,B)+h*pair(g,r-P*r+R*err)
        @test !iszero(pair(J,P*d)) && !iszero(pair(g,P*r))
        # Quartic coefficients with the flat-path identities imposed.
        a,b,c,w = 1+im,2-im,m,3im
        F = w-3*pair(B,d)
        G = -3*pair(d,H*d)
        u = (a+3*pair(k,2J-H*k)+3*h^2*pair(g,R*g),
             4*(b+3*pair(k,B)+3*h*pair(g,r-P*r+R*err)),
             6*(c+pair(J,d)+2*pair(B,R*B)-pair(J,P*d)),
             4*(w-3*pair(B,P*d)),0)
        for s in Qx[-3,-1,0,1//3,2]
            js = J+2s*B+s^2*H*d
            phi = a+4s*b+6s^2*c+4s^3*F+s^4*G
            @test phi+3*pair(js,R*js)==evalpoly(s,u)
        end
    end
    # Eliminating u from -u²/2 + u*x²/2 - x⁴/24 leaves x⁴/12.
    @test -1+1==0 && -1+3==2
    @test factorial(4)*(-1//8+1//4-1//24)==2
    # Exponents in L for cap, bulk and projected terms after division.
    K,A,X,F = -6,-963//800,29//2,-81//2
    @test 28+1//2+3*(-14//3+K)==-7//2
    @test 1+2K==-11 && 5//2+K==-7//2
    @test 28+2A+X+F==-163//400
    @test 28+2A+15+K+F==-2363//400
end

@testset "Pooling the same terminal centre on the two histories" begin
    # Rational quadrature exact on the first two moments of the uniform part.
    for S in 2:6, B in (1//1, 3//2, 7//3)
        b = B/S^2
        p = inv(B)
        weights = [(1-p)/6+p/2, 2*(1-p)/3, (1-p)/6+p/2]
        centres = [-S,0,S]
        avg(f) = sum(w*f(u) for (w,u) in zip(weights,centres))
        @test sum(weights)==1 && all(>=(0),weights)
        @test avg(identity)==0
        v = avg(abs2)
        @test v==S^2//3 + 2/(3b)
        # Factor out the endpoint Gaussian in the integrated second derivative.
        @test -(1-p)*b + p*b*(B-1)==0
        for x in (-2//3,1//5,1//1), y in (-2//1,3//2)
            # Numerators in common and difference coordinates, before sqrt(2).
            u = S//3
            @test (x-u)^2+(y-u)^2 == ((x+y-2u)^2+(x-y)^2)/2
            # Two square-free pair sources. The conditional response is
            # exp((g*t+h*s)*u + (g*t+h*s)^2/(2b)), t²=s²=0.
            g,h = x+im*y,y+im*x
            mixed(z) = g*h*(z^2+inv(b))
            pooled = avg(mixed)-avg(z->g*z)*avg(z->h*z)
            separate = avg(z->mixed(z)-(g*z)*(h*z))
            @test separate==g*h/b
            @test pooled-separate==v*g*h != 0
            # Nonlinear common row. The Gaussian current includes -b*row''.
            c,d = 2x-y,x+3y
            old = (g-b*c)*(h-b*d)/b-b*c*d
            @test pooled-g*d-h*c-old==v*g*h
        end
    end
    @test 15//2+56//6<20
    @test 2*20-55//3>21
    @test -55+8 < -42
    @test 28+55-2*42 == -1
end

@testset "Deterministic terminal plateau and signed Gaussian comparison" begin
    # First r coordinates are common null lifts. The difference is a
    # nonorthogonal reading of the regular variables. No conjugation in H.
    Rw = Rational{BigInt}
    Cw = Complex{Rw}
    for r in 1:4, b in (1//5,2//7), λ in (1//2,2//1), t in (-9,0,1,13)
        n = r+1
        D = Rw[(2i-j)//5 for i=1:r,j=1:n]
        H = Diagonal(Cw[i+im*(-1)^i for i=1:n])
        V = Rw[i+j for i=1:n,j=1:n]
        B = H+im*V
        T = Matrix{Rw}(I,r,r)
        plus = hcat(T,D)
        minus = hcat(T,-D)
        M = [zeros(Cw,r,r) zeros(Cw,r,n); zeros(Cw,n,r) B]
        M += b/2*((λ+im*t)*transpose(plus)*plus+(λ-im*t)*transpose(minus)*minus)
        base = B+λ*b*transpose(D)*D
        S = B+b*(λ+t^2/λ)*transpose(D)*D
        @test det(M)==(λ*b)^r*det(S)
        @test abs2(det(S))>=abs2(det(base))
        z = Cw[im-j for j=1:n]
        @test real(dot(z,S\z))>=0
        @test M[r+1:end,r+1:end]-M[r+1:end,1:r]*(M[1:r,1:r]\M[1:r,r+1:end])==S
    end
    # The lower and upper rate tests bracket log(2) by 2/3 and 3/4.
    @test 2*(9//64)-1//8 < (2//3)/4
    @test -(1//2)*(1//2)+(3//4)/4 < 0
    @test (15+9)*8//9>21
    @test 18-55//3 < 0
    @test 55//3+18<38
    @test 15-55//3 < 0
    @test 2*(38+4)<86
    # The factor r/4 is dictated by the vector norm, not its square.
    @test 1//4 > (3//4)/4
end

@testset "Joint residues on the physical exit spins" begin
    # On j=n+p/2 a whole step advances n by one even at p=1.
    # Pairing two spin lists eliminates one common circle. A twist
    # belongs on just one side. Use exact fourth roots of unity.
    for p in 0:1, u in 0:3, k in 0:3
        twist(n) = im^(k*fld(2n+p,2))
        left = im^u*twist(2)*conj(twist(1))
        right = conj(im^u)
        @test left*right == im^k
        @test (left*right==1)==(k==0)
        @test left*conj(left)==1
    end
    # A toy pair with arbitrary signed insertions and both translated grids.
    # Reconstruct every sector by Fourier inversion.
    Cq = Complex{Rational{Int}}
    for p in 0:1, q in 0:1
        z = [Cq(i+2j+p,j-3i-q) for i=0:3,j=0:3]
        H = [sum(z[i+1,j+1]*im^(k*i+l*j) for i=0:3,j=0:3)
             for k=0:3,l=0:3]
        for i in 0:3,j in 0:3
            single = sum(H[k+1,l+1]*conj(im^(k*i+l*j)) for k=0:3,l=0:3)*(1//16)
            @test single==z[i+1,j+1]
            @test fld(2i+p,2)==i && fld(2j+q,2)==j
        end
    end
    @test 44+27+11-100 == -18
    @test 125 < 200 < 900
    @test 15 < 20 < 41//2
    @test 2*900-400>0
end

@testset "Broad exit law from tangential Fourier decay" begin
    # Use a shear whose first rows are actual measured coordinates.
    # Nulls are allowed to turn, and the transverse phase can vary.
    Qb = Rational{BigInt}
    for n in 1:4, k in 1:7, a in (-1,1)
        C = Qb[(i==j)+(i//(k+1)) for i=1:n+1,j=1:n]
        Z = inv(transpose(C)*C)*transpose(C)
        x = Qb[i//(i+2) for i=1:n]
        v = Qb[(a*i)//(i+1) for i=1:n+1]
        ell = [a; zeros(Qb,n-1)]
        L = v*transpose(ell)
        # On the curved graph y=C*x+v*(ell'*x)^2/2.
        y = C*x+v*(transpose(ell)*x)^2/2
        Jc = C+L*(transpose(ell)*x)
        @test Z*C==I
        @test Z*Jc==I+Z*L*(transpose(ell)*x)
        @test [Z; zeros(Qb,1,n+1)]*y==[x+Z*v*(transpose(ell)*x)^2/2; 0]
        # In graph coordinates z=y-y0(d), motion d. Forgetting the
        # derivative of y0 would give a spurious term linear in z.
        d = a//(k+1)
        z = a//(k+3)
        y0(t) = t+t^2/3
        s(t,u) = (2+t)*(u-y0(t))^2
        dx(t,u) = (u-y0(t))^2-2*(2+t)*(u-y0(t))*(1+2t/3)
        dy(t,u) = 2*(2+t)*(u-y0(t))
        u = y0(d)+z
        @test dx(d,u)+dy(d,u)*(1+2d/3)==z^2
        @test dx(d,u)!=z^2
        @test s(d,u)==(2+d)*z^2
        @test det(Qb[1 0; 1+2d/3 1])==1
    end
    # Exact masses of the triangular Fourier density on a subinterval.
    for T in 1:6, r in 1:5
        mass = sum(2T-2j-1 for j=0:T-1)//T^2
        @test mass==1
        # If each coordinate is restricted to |t|<=T/5, integrate
        # the linear density and compare with the supremum bound.
        @test (1-(4//5)^2)^r < (2//5)^r
    end
    @test 150<160 && 20+2*160+40<450
    @test 450+20+2*21 < 550 < 1000
    @test 1800+8+15//2 < 4000
    @test 1800+160+8-2000 < 0
    @test 1800-1000 > 790 > 780
    @test 15 < 41//2
end

@testset "Finite separability margin for the commuting probes" begin
    R = Rational{BigInt}
    C = Complex{R}
    I2 = Matrix{C}(I,2,2)
    ops = (I2,C[0 1;1 0],C[0 -im;im 0],C[1 0;0 -1])
    I4 = kron(I2,I2)
    outer(z) = z*z'
    # A correlated average of local phase rotations after stripping
    # the independent part. Its entrywise action fixes the identity.
    phase = C(3+4im)/5
    z = C[phase,conj(phase)]
    residual = (outer(kron(z,z)) + outer(kron(conj(z),z)))/2
    @test residual .* I4 == I4
    for b in R[0,1//3,3//4,99//100]
        d = (1-b)*I2+b*ones(C,2,2)
        w = (1-b)^2
        rest = b*kron(d,ones(C,2,2))+b*(1-b)*kron(ones(C,2,2),I2)
        @test kron(d,d).*residual == w*I4 + rest.*residual
        # A Hermitian error with complex entries and unequal diagonals.
        E = w*(outer(C[1,im,-1,2im])-outer(C[0,1,im,-1]))/128
        total = zero(R)
        assembled = zero(I4)
        for A in ops, B in ops
            S = kron(A,B)
            c = tr(E*S)/4
            @test isreal(c)
            t = real(c) < 0 ? -1 : 1
            product_sum = sum(kron(I2+u*A,I2+t*u*B) for u in (-1,1))/2
            @test product_sum == I4+t*S
            total += abs(real(c))
            assembled += abs(real(c))*product_sum
        end
        @test total^2 <= 4sum(abs2,E) < w^2
        @test (w-total)*I4+assembled == w*I4+E
        # A product outer factor is a product diagonal filtering operation.
        a = C[1,1+im]
        K = kron(Diagonal(a),Diagonal(z))
        @test outer(kron(a,z)).*E == K*E*K'
    end
    # With no independent noise the ideal identity sits at the boundary.
    # Arbitrarily small nonlocal phases entangle the positive X product.
    for n in BigInt[2,17,1000,10^6]
        u = C(n+im)/C(n-im)
        @test abs2(u)==1 && abs2(u-1) <= 4//n^2
        @test !iszero(det(C[u conj(u); conj(u) u]))
    end
end

# Appendix AC.6. Exterior phases conjugate to doubled spin deviations.
module ShiftedExterior
using LinearAlgebra, Test

# One monomial of the boundary polynomial in T. The input xi is
# 2(l-Ja)/sqrt(J) in doubled spins. Index repetitions are allowed.
function multiplier(D,x,xi,word)
    v=-D*x-im*xi
    function wick(w)
        isempty(w) && return one(eltype(v))
        i=w[1]
        a=v[i]*wick(w[2:end])
        for j=2:length(w)
            a+=D[i,w[j]]*wick(w[setdiff(2:length(w),[j])])
        end
        a
    end
    wick(collect(word))
end

# Right side after moving T through the hard integral. The test
# amplitude is the monomial prod(tau[k] for k in factors).
function contracted(K,U,b,tau,word,factors)
    A=transpose(U)*inv(K)
    ell=A*b
    function apply(w,f)
        if isempty(w)
            return prod((tau[k] for k in f),init=one(eltype(ell)))
        end
        i=w[1]
        a=ell[i]*apply(w[2:end],f)
        for j in eachindex(f)
            a-=im*A[i,f[j]]*apply(w[2:end],f[setdiff(eachindex(f),[j])])
        end
        a
    end
    apply(collect(word),collect(factors))
end

# kappa gives the near-incidence rate per unit force, and d is
# the degree of a homogeneous annihilator. Leave room at both ends.
function exponents(kappa::Rational,d::Integer,loss::Integer)
    @assert kappa>0 && d>0 && loss>=0
    a=1//64
    gain=min(kappa,a)/2
    epsilon=gain/(2d)
    m=floor(BigInt,loss/gain)+1
    (;a,gain,epsilon,m)
end

const Q=Rational{BigInt}
const C=Complex{Q}

# Independent tensor quadrature for a diagonal complex precision.
# Use moments of a scalar normal about its complex mean via binomial
# expansion, and recover polynomial coefficients by interpolation.
function functional(K,mu,n)
    grid=collect(Q,0:n)
    V=[x^j for x in grid,j=0:n]
    moments=C[sum(binomial(k,2j)*mu^(k-2j)*prod(1:2:2j-1;init=1)/K^j
                  for j=0:k÷2) for k=0:n]
    grid,transpose(V)\moments
end
function integrate(f,K,mu,n)
    h,p=functional(K[1,1],mu[1],n)
    k,q=functional(K[2,2],mu[2],n)
    sum(p[i]*q[j]*f(C[h[i],k[j]]) for i in eachindex(p),j in eachindex(q))
end
@testset "Commuting boundary derivatives under a complex hard integral" begin
    K=diagm(C[2+im,3-2im])
    U=C[1 2;0 1]
    b=C[3-im,1+im]
    D=transpose(U)*inv(K)*U
    for x in (C[0,0],C[2,-1]), word in ([1],[2,1],[1,1,2],[2,1,2,2]), f in (Int[],[1],[1,2],[2,2,1])
        mu=im*(K\(b+U*x))
        degree=length(word)+length(f)
        lhs=integrate(K,mu,degree) do t
            multiplier(D,x,transpose(U)*t,word)*prod(t[f];init=C(1))
        end
        rhs=integrate(t->contracted(K,U,b,t,word,f),K,mu,degree)
        @test lhs==rhs
        @test multiplier(D,x,b,word)==multiplier(D,x,b,reverse(word))
    end
    # Omitting the contraction would fail even on a constant.
    @test multiplier(D,zeros(C,2),zeros(C,2),[1,1])==D[1,1]!=0
    for m=1:6
        for n=0:m-1
            @test iszero(contracted(K,U,C[0,2],b,fill(1,m),fill(1,n)))
        end
        @test !iszero(contracted(K,U,C[0,2],b,fill(1,m),fill(1,m)))
    end
end

@testset "Loss budget independent of differential order" begin
    for k in (1//100000,1//80,1//4), d in (1,3,120), loss in (0,200,5000)
        (;a,epsilon,m,gain)=exponents(k,d,loss)
        @test 0<epsilon<a
        @test k-d*epsilon>=gain
        @test all(r*a-(d-r)*epsilon>=gain for r=1:d)
        @test m*gain>loss
        @test all(j//2-1-max(0,3-j)*a>=j*a for j=3:21)
        @test all(j//2-1//2-epsilon-max(0,2-j)*a>=j*a for j=2:21)
    end
end

@testset "A symmetric pair of shifts mimics a mixed response" begin
    D = diagm(C[2,3])
    ell = C[1+im,2-im]
    # The mixture is the old Gaussian times cosh(xᵀell).
    @test iszero(D[1,2]) && !iszero(ell[1]*ell[2]-D[1,2])
    # q(y) = ell₂ y₁ - ell₁ y₂ removes both components.
    q(y) = ell[2]*y[1] - ell[1]*y[2]
    @test all(iszero(q(sign*ell)) for sign in (-1,1))
    # A regular Gaussian with block D+I survives at this real phase.
    @test !iszero(q((D+I-D)*C[1,0]))
end

@testset "Summing the six fractions and the transverse derivatives" begin
    # Complex symmetric precision with six independent ratio directions.
    K = diagm(C[j+im for j=1:8])
    U = Matrix{C}(I,8,8)
    B = [Matrix{C}(I,6,6); C[1 1 0 0 0 0; 0 0 0 0 1 -1]]
    D = transpose(U)*(K\U)
    L = transpose(U)*(K\B)
    S = transpose(B)*(K\B)
    H = [K -im*B; -im*transpose(B) zeros(C,6,6)]
    rhs = [U; zeros(C,6,8)]
    direct = transpose(rhs)*(H\rhs)
    correction = L*(S\transpose(L))
    @test direct == D - correction
    @test direct != D && direct != D + correction
    @test direct == transpose(direct) && direct != adjoint(direct)
    n = K*C[-1,-1,0,0,0,0,1,0]
    @test iszero(transpose(n)*L)
    @test direct*n == D*n

    # At x=1 the mth negative derivative of exp(-h*x^2/2), divided
    # by that Gaussian, obeys P_(m+1)=h*(P_m - m*P_(m-1)).
    old, current = BigInt[0], BigInt[1]
    for m=0:24
        lowest = findfirst(!iszero,current)-1
        @test lowest == cld(m,2)
        @test (lowest-13//2 > -1) == (m>=11)
        @test (m//4-13//2 > -1) == (m>22)
        old,current = current, [0; current - m*[old;zeros(BigInt,length(current)-length(old))]]
    end
    @test 5//2+3-13//2 == -1
end

end # module ShiftedExterior
