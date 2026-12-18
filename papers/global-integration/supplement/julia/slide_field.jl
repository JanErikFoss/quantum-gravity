module SlideField
export K, ii, prime, root, adj2, inv2, det2, fielddet, fieldsolve
# Ordinary reductions are performed on integers. The quadratic extension
# represents i as well as square roots of nonsquares of the prime field.
const prime=1000003
struct K <: Number
    x::Int
    y::Int
    K(x::Integer,y::Integer=0)=new(mod(x,prime),mod(y,prime))
end
K(x::K)=x
const ii=K(0,1)
Base.convert(::Type{K},x::Integer)=K(x)
Base.promote_rule(::Type{K},::Type{T}) where {T<:Integer}=K
Base.show(io::IO,z::K)=print(io,z.x,"+",z.y,"i")
Base.:+(u::K,v::K)=K(u.x+v.x,u.y+v.y)
Base.:-(u::K,v::K)=K(u.x-v.x,u.y-v.y)
Base.:-(u::K)=K(-u.x,-u.y)
Base.:*(u::K,v::K)=K(u.x*v.x-u.y*v.y,u.x*v.y+u.y*v.x)
Base.:/(u::K,v::K)=u*inv(v)
function Base.inv(u::K)
    d=mod(u.x^2+u.y^2,prime)
    iszero(d) && throw(DivideError())
    t=invmod(d,prime)
    K(u.x*t,-u.y*t)
end
function root(a::K)
    @assert iszero(a.y)
    t=powermod(a.x,(prime+1)÷4,prime)
    w=K(t)
    w*w==a ? w : ii*w
end
det2(M)=M[1,1]*M[2,2]-M[1,2]*M[2,1]
adj2(M)=[M[2,2] -M[1,2];-M[2,1] M[1,1]]
inv2(M)=adj2(M).*inv(det2(M))
function fieldsolve(A,B)
    n=size(A,1)
    @assert size(A,2)==size(B,1)==n
    M=hcat(A,B)
    d=one(K)
    for i=1:n
        r=findfirst(j->!iszero(M[j,i]),i:n)
        isnothing(r) && return zero(K),nothing
        h=r+i-1
        if h!=i
            M[i,:],M[h,:]=M[h,:],M[i,:]
            d=-d
        end
        d*=M[i,i]
        M[i,:].*=inv(M[i,i])
        for j=1:n
            if j!=i && !iszero(M[j,i])
                x=M[j,i]
                for k=i:size(M,2)
                    M[j,k]-=x*M[i,k]
                end
            end
        end
    end
    d,M[:,n+1:end]
end
fielddet(A)=first(fieldsolve(A,zeros(K,size(A,1),0)))
end