module Response267
using LinearAlgebra
export active, source, bracket, lowmass

# Opposite-edge order on a final face (older vertex, older vertex, newest).
# Positions 1 and 2 are spokes, position 3 is the pre-existing edge.
active(X,M=Inf)=X[3]>0 && max(X[1],X[2])>0 && maximum(X)<=M

function source(cell,g,t;out=t)
    weight(s,n)=n==0 ? 1.0 : exp(s*n/2)
    (X,Z,y)->weight(t,g(X))*weight(out,g(Z))*cell(X,Z,y)
end

# Upper and lower supporting secants for the mean density of a maximizing
# eigenvector at zero source. The matrix is real symmetric, possibly signed.
function bracket(S,counts,f,h)
    @assert f>0 && h>0 && issymmetric(S)
    function pressure(s)
        D=Diagonal(exp.((s/2).*counts))
        log(opnorm(D*S*D))/f
    end
    p=pressure(0)
    ((p-pressure(-h))/h,(pressure(h)-p)/h)
end

# Given r=norm(Q*S*Q)/norm(S), an extremal eigenstate puts at most this
# much probability on the range of the orthogonal projection Q.
lowmass(r)=inv(1+max(0,1-r)^2)
end