# Independent arithmetic check of the one-dimensional envelopes and the
# empty-spoke compression argument. Run with Julia 1.12, no packages.
using Test, LinearAlgebra

# Upper fourth root. Bracket the answer entirely in integer arithmetic.
function fourth(x)
    Q = big(10)^9
    T = numerator(x)*Q^4
    B = denominator(x)
    z = isqrt(isqrt(T ÷ B))
    z += z^4*B < T
    @assert (z-1)^4*B < T <= z^4*B
    return z//Q
end
invpow(h, k) = fourth(1//h^k)
thousand(v) = [big(0); big.(v)] .// 1000
dec(v) = [big(0); big.(v)] .// 10000

# An envelope is stored at heights 2..7, with 1 a dummy index.
const X = [thousand([292,268,145,120,98,88]),
           dec([2380,1960,1400,1280,1180,1150]),
           dec([1752,1550,1339,1284,1259,1084]),
           dec([793,723,654,631,623,480]),
           dec([89,78,68,65,64,39])]
const Y = [thousand([214,170,169,163,163,145]),
           dec([1750,1628,1563,1517,1516,1316]),
           dec([1217,1179,1138,1111,1107,923]),
           dec([421,413,402,394,392,301]),
           dec([18,18,17,17,17,11])]
const A = big.([5750,3750,2452,665,20]) .// 10000
const B = big.([6200,5054,2875,611,9]) .// 10000
const D = big.([310,222,100,8]) .// 1000

# One initial sum with the more precise single-corner coefficients.
const coeff = thousand([490,610,409,400,375,376,358,367,361,375,
                        394,419,403,415,425,436,447,458,468,479,
                        489,499,509,519,529,538,547,557,566,575])
const pair = ([427], [510,444], [655,560,551], [763,686,661,639],
              [912,740,767,732,711], [1014,930,857,822,826,831])
function firstsingle()
    x = [i<=7 ? X[1][i] : coeff[i]*invpow(i,3) for i=1:31]
    U(i) = sum(k*x[k] for k=2:i)
    T(i) = sum((x[k]/k for k=i+1:31); init=big(0)//1) +
           (4//3)*(2//5)*invpow(31,3)
    @test all(coeff[i]*invpow(i,3) <= X[1][i] for i=2:7)
    @test maximum(coeff[8:31]) <= A[1]
    @test T(7) < 12154//100000
    @test U(31) < 2718//100
    @test sum(i*x[i]^3 for i=2:31)+4*(2//5)^3*invpow(31,1) < D[1]
    for i=2:7
        v = x[i]^2+B[1]^2*T(7)
        for k=2:7
            h = max(i,k)
            v += k*x[k]*(pair[h-1][min(i,k)-1]//(1000h))^2
        end
        @test v <= X[2][i]
    end
    for i=8:31
        @test fourth(i^3//1)*(x[i]^2+B[1]^2*(U(i)/i^2+T(i))) < A[2]
    end
    @test single_tail(31,2//5,B[1],U(31)) < A[2]
end

single_tail(n,a,b,u) = a^2*invpow(n,3) +
    b^2*(32a/15+max(0,u*invpow(n,5)-4a/5))

function propagate()
    n = 7
    for k=1:4
        x,y,a,b = X[k],Y[k],A[k],B[k]
        @test issorted(y[2:end]; rev=true) && y[end] >= b/(n+1)
        w = max(maximum(x),a*invpow(n,3))
        g = max(maximum(y),b/n)
        u = sum(i*x[i] for i=2:n)
        v = sum(i*y[i] for i=2:n)
        if k>1
            @test single_tail(n,a,b,u) <= A[k+1]
            @test sum(i*x[i]^3 for i=2:n)+4a^3*invpow(n,1) <= D[k]
        end
        @test 2b^3+b^2*max(0,v/n-b)+max(a*b*w*invpow(n,3),b^2*g/n) <= B[k+1]
        for i=2:n
            join(z) = sum(q*z[q]*y[max(i,q)]^2 for q=2:n)
            if k>1
                @test x[i]^2+join(x)+(4//3)*a*b^2*invpow(n,3) <= X[k+1][i]
            end
            @test max(w*x[i]*y[i],g*y[i]^2)+join(y)+b^3/n <= Y[k+1][i]
        end
    end
    t = 1//40
    @test max(A[end],B[end]) <= t
    @test all(max(fourth(i^3//1)*X[end][i],i*Y[end][i]) <= t for i=2:7)
    @test 4t^3/(1-t^3) < 63//1000000
    @test 7*maximum(Y[2])^2 < 1 && B[2]^2 < 8
    e = big(262)//1000
    for d in D
        e = e^2+d
    end
    @test e < 1//10
end

function isolation()
    q,r = 328//1000,379//1000
    @test (262//1000)^3+D[1] <= q && (262//1000)^2+D[1] <= r
    for (d,z) in zip(D[2:end],[477,513,514] .// 1000)
        @test q >= r^2 && z > q && (z-q)*(z-r^2) >= d^2
        @test r^2+d <= z
        q = r = z
    end
    @test q+63//1000000 < 515//1000
    @test (515+2)//998 < 52//100
    # An unrestricted diagonal perturbation violates the proposed improvement.
    @test 328+222 > 477
    # At the two extreme tilts the exact product formula holds on child
    # blocks. Equal one-site marginals by themselves do not suffice.
    for s in (-4.0, 4.0)
        p = [0.2,0.6,0.9]
        child = prod(1-x+x*exp(s/3) for x in p)
        joint = sum(exp(s*sum(bits)/3)*prod(bits[i]==1 ? p[i] : 1-p[i] for i=1:3)
                    for bits in Iterators.product(0:1,0:1,0:1))
        @test child ≈ joint
        @test (1+exp(s))/2 > ((1+exp(s/3))/2)^3
    end
    # A gap alone allows an exactly bimodal counting law.
    v = [1.0,0,0,1]/sqrt(2)
    @test svdvals(v*v')[2] < 1e-14
    @test sum(abs2,v[1:2]) ≈ 0.5
end

@testset "Analytical envelopes, isolation and concentration controls" begin
    firstsingle()
    propagate()
    isolation()
end
