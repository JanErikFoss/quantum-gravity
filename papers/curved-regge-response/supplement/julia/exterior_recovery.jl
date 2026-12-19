module ExteriorRecovery
export kernels, moment, evaluated, aligned_gradient

# Sparse polynomials on the unit interval with zero extensions.
# Up to order k the classical boundary derivatives vanish.
function kernels(k::Integer)
    k>=0 || throw(DomainError(k))
    d=2*((k+3)÷2)
    p=k+2
    n=d+k+1
    high=Dict(d-1+p*j=>(-1)^j*binomial(big(n),j)//factorial(big(d-1)) for j=0:n)
    low=Dict(i-d=>-v*(factorial(big(i))÷factorial(big(i-d))) for (i,v) in high if i>=d)
    (;d,high,low)
end

function moment(f,q)
    sum(v/(i+q+1) for (i,v) in f)
end

# Recover a polynomial value at zero, using an arbitrary real scaling.
function evaluated(K,q,width)
    w=moment(K.low,q)
    if q>=K.d
        w+=prod(big(q-K.d+1):big(q))*moment(K.high,q-K.d)
    end
    width^q*w
end

# Old exterior test model. A unit ket rotating in a real plane with
# an arbitrary smooth scalar phase, and a second ray at angle phi.
# Character removes the aligned phase. Gaussian center A(x)=A0+x.
function aligned_gradient(J,a,A0,x,phi)
    sqrt(J)*(a-A0-x-a*tan(x-phi))
end
end