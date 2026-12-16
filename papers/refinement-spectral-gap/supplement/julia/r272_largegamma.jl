module LargeGamma272
export certificate, tracecap

"""Bound the trace norm after dividing out phi. n is doubled spin."""
function tracecap(n,gamma,r)
    n>=0 && r>=0 || throw(DomainError((n,r)))
    n==0 && return 1.
    iszero(gamma*r) && return float(n+1)
    min(n+1,48/(abs(gamma)*r*min(1,r)))
end

"""Exact integer/rational sufficient inequalities for R272.
Returns the squared bound for the sparse rows and fourth power for dense rows.
Failure of these bounds is inconclusive about contraction."""
function certificate(gamma::Integer)
    g=abs(big(gamma))
    g>=48 || throw(DomainError(gamma))
    sparse2=(576//g)^2
    dense4=big(360000)^4*(48//g)^11
    budget=(big(1)//6)^2-sparse2
    (;sparse2,dense4,passes=budget>0 && dense4<=budget^2)
end
end
