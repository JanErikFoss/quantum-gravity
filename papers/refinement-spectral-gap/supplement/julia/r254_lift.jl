# Zero-exterior singlets are trivalent. Counting measure on seam labels.
edge254(i,j)=minmax(i,j)
edges254(F)=Set(edge254(i,j) for face in F for i in face for j in face if i<j)
vertex254(F)=maximum(maximum,F)
loop254(F,p,n)=Dict(e=>(p in e ? n : 0) for e in edges254(F))
admit254(a,b,c)=abs(a-b)<=c<=a+b && iseven(a+b+c)
function lift254(F,x,anchor)
    G=NTuple{3,Int}[]
    z=copy(x)
    t=vertex254(F)
    for face in F
        a=anchor(face)
        if isnothing(a)
            push!(G,face)
            continue
        end
        @assert a in face
        b,c=filter(i->i!=a,face)
        t+=1
        z[(a,t)]=0
        z[(b,t)]=x[edge254(a,b)]
        z[(c,t)]=x[edge254(a,c)]
        for (i,j) in ((a,b),(a,c),(b,c))
            push!(G,(minmax(i,j)...,t))
        end
    end
    G,z
end