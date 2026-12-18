module SlideElimination
using LinearAlgebra
using ..SlideField
using ..SlideHessian
export update_series, factorize!, solve!, matrix, testsolve, jets, quartics
const Rows=Vector{Dict{Int,K}}
const Block=Tuple{Vector{Int},Vector{Int},Matrix{K},Matrix{K}}
function matrix(E,t=K(1),s=K(1))
    A=[Dict{Int,K}() for j=1:E.n]
    addterms!(A,E.fixed)
    addterms!(A,E.direct,t)
    addterms!(A,E.reciprocal,inv(t))
    for i in E.measured
        A[i][i]=get(A[i],i,K(0))-s/4
    end
    for row in A
        filter!(p->!iszero(last(p)),row)
    end
    A
end
function pivot(A,live)
    h=typemax(Int)
    a=0
    for i in live
        n=length(A[i])
        if n<h
            a=i
            h=n
        end
    end
    if h==0
        error("empty active row $a with $(length(live)) variables left")
    end
    if haskey(A[a],a)
        p=[a]
    else
        j=argmin(i->(length(A[i]),i),keys(A[a]))
        p=[a,j]
    end
    p
end
function factorize!(A::Rows)
    live=BitSet(1:length(A))
    blocks=Block[]
    value=K(1)
    while !isempty(live)
        p=pivot(A,live)
        B=[get(A[i],j,K(0)) for i in p,j in p]
        G=length(p)==1 ? inv.(B) : inv2(B)
        value*=length(p)==1 ? B[1] : det2(B)
        q=sort!(setdiff(unique(j for i in p for j in keys(A[i])),p))
        R=[get(A[i],j,K(0)) for i in p,j in q]
        U=G*R
        push!(blocks,(p,q,G,U))
        for (i,x) in enumerate(q)
            row=A[x]
            for y in p
                delete!(row,y)
            end
            for j=1:i
                y=q[j]
                s=R[1,i]*U[1,j]
                if length(p)==2
                    s+=R[2,i]*U[2,j]
                end
                if !iszero(s)
                    a=get(row,y,K(0))-s
                    if iszero(a)
                        delete!(row,y)
                        delete!(A[y],x)
                    else
                        row[y]=a
                        A[y][x]=a
                    end
                end
            end
        end
        for j in p
            empty!(A[j])
            delete!(live,j)
        end
    end
    value,blocks
end
function solve!(B,blocks)
    for (p,q,G,U) in blocks, k in axes(B,2)
        x=B[p[1],k]
        y=length(p)==2 ? B[p[2],k] : K(0)
        if !iszero(x) || !iszero(y)
            for (i,a) in enumerate(q)
                B[a,k]-=U[1,i]*x
                length(p)==2 && (B[a,k]-=U[2,i]*y)
            end
            B[p[1],k]=G[1,1]*x
            if length(p)==2
                B[p[1],k]+=G[1,2]*y
                B[p[2],k]=G[2,1]*x+G[2,2]*y
            end
        end
    end
    for (p,q,G,U) in Iterators.reverse(blocks), k in axes(B,2)
        for (i,a) in enumerate(q)
            x=B[a,k]
            if !iszero(x)
                B[p[1],k]-=U[1,i]*x
                length(p)==2 && (B[p[2],k]-=U[2,i]*x)
            end
        end
    end
    B
end
function testsolve(A,B,T)
    for i in eachindex(A),k in axes(B,2)
        h=K(0)
        for (j,a) in A[i]
            h+=a*B[j,k]
        end
        @assert h==T[i,k]
    end
    true
end
function jets(E;order=5,b=varying(E))
    A=matrix(E)
    d,blocks=factorize!(deepcopy(A))
    B=zeros(K,E.n,length(b))
    for (j,i) in enumerate(b)
        B[i,j]=1
    end
    coeff=Matrix{K}[]
    for k=0:order
        X=solve!(copy(B),blocks)
        @assert testsolve(A,X,B)
        push!(coeff,X[b,:])
        @assert transpose(coeff[end])==coeff[end]
        fill!(B,K(0))
        B[E.measured,:]=X[E.measured,:].*inv(K(4))
    end
    d,coeff
end
# Series coefficients of det(I+H^-1 Delta) by the logarithmic
# derivative, using a solve at the constant term.
function ratio(E,t,U)
    b=varying(E)
    A=[Dict{Int,K}() for j=1:E.n]
    addterms!(A,E.direct,t-1)
    addterms!(A,E.reciprocal,inv(t)-1)
    L=[get(A[i],j,K(0)) for i in b,j in b]
    update_series(U,L)
end
function update_series(U,L)
    W=[h*L for h in U]
    id=Matrix{K}(I,size(L)...)
    W[1]+=id
    d,G=fieldsolve(W[1],id)
    @assert !iszero(d)
    # A(u) C(u)=A'(u)
    C=Matrix{K}[]
    dets=K[d]
    for j=1:length(W)-1
        X=W[j+1].*K(j)
        for k=1:j-1
            X-=W[k+1]*C[j-k]
        end
        push!(C,G*X)
        push!(dets,sum(tr(C[k])*dets[j-k+1] for k=1:j)/K(j))
    end
    dets
end
function quartics(E,U;wall=K(1))
    V=K[x^j for x=1:5,j=0:4]
    z(t)=isnothing(wall) ? ratio(E,t,U) : ratio(E,t,U).*inv(t*(t+wall)^2)
    P=last(fieldsolve(V,transpose(hcat(z.(K.(1:5))...))))
    # Laurent support is confined to the varying rows and columns.
    # Enough extra points certify the identity after clearing powers.
    for t in K.(6:(2length(varying(E))+1))
        @assert z(t)==[evalpoly(t,p) for p in eachcol(P)]
    end
    P
end
end