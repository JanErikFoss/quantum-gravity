module SlidePeriodRank
export joint_certificate, scale_certificate, period_numerators
# Polynomial coefficients in increasing order, in any field of
# characteristic zero or large enough for the divided recurrence.
function mul(a,b)
    T=eltype(a)
    c=fill(zero(T),length(a)+length(b)-1)
    for i in eachindex(a), j in eachindex(b)
        c[i+j-1]+=a[i]*b[j]
    end
    c
end
function powers(a,n)
    p=[[one(eltype(a))]]
    for j=1:n
        push!(p,mul(p[end],a))
    end
    p
end
# If the input is P(t,u) through order n in u, column i+1 of
# the output represents P(t,0)^i [u^i] sqrt(P(t,0)/P(t,u)).
function period_numerators(P)
    T=eltype(P)
    n=size(P,2)-1
    @assert size(P,1)==5 && n>=1
    p=powers(P[:,1],n)
    B=[[one(T)]]
    for j=1:n
        h=fill(zero(T),4j+1)
        for k=1:j
            h.-=T(2j-k).*mul(mul(P[:,k+1],p[k]),B[j-k+1])
        end
        push!(B,h.*inv(T(2j)))
    end
    B
end
function scale_certificate(P,alpha,beta)
    T=eltype(P)
    n=size(P,2)-1
    p=powers(P[:,1],n)
    B=period_numerators(P)
    A=T[0,alpha*beta,-alpha-beta,1]
    derivative(a)=[T(i)*a[i+1] for i=1:length(a)-1]
    D=mul(A,P[:,1])
    d=mul(derivative(A),P[:,1])+T(1-2n).*mul(A,derivative(P[:,1]))
    M=fill(zero(T),4n+6,5n+1)
    for j=0:n
        M[2:4n+2,j+1].=mul(B[j+1],p[n-j+1])
    end
    for j=0:4n-1
        col=n+2+j
        M[j+1:j+7,col].=d
        j==0 || (M[j:j+7,col].+=T(2j).*D)
    end
    M
end
# The jets must use one *shared* nonzero normalizing determinant.
function joint_certificate(P,alpha,beta)
    m=length(P)
    n=6m-1
    rows=4n+6
    M=zeros(eltype(first(P)),m*rows,m*rows)
    for i=1:m
        @assert size(P[i])==(5,n+1)
        F=scale_certificate(P[i],alpha[i],beta[i])
        r=(i-1)*rows
        c=n+1+(i-1)*4n
        M[r+1:r+rows,1:n+1]=F[:,1:n+1]
        M[r+1:r+rows,c+1:c+4n]=F[:,n+2:end]
    end
    M
end
end