module ProjectedRadial
using LinearAlgebra
export boundary_action, radial_sample, mixed

# Independent coordinate simplex implementation. Time is last.
# Vertices are columns, with one more vertex than dimensions.
function boundary_action(P)
    n,m=size(P)
    m==n+1 || throw(DimensionMismatch())
    g=Diagonal([fill(1,n-1);-1])
    C=inv([P;ones(eltype(P),1,m)])[:,1:n] # affine facet gradients
    G=C*g*C'
    all(diag(G).<0) || throw(DomainError("nonspacelike facet"))
    function hinge(i,j)
        V=P[:,setdiff(1:m,(i,j))]
        D=V[:,2:end].-V[:,1]
        volume=sqrt(det(D'*g*D))/factorial(n-2)
        u=G[i,j]/sqrt(G[i,i]*G[j,j])
        volume*sign(u)*acosh(abs(u))
    end
    sum(hinge(i,j) for j=2:m for i=1:j-1)
end

# Four vertices in a spacelike plane and a distant point.
# Projection along the third spatial axis gives the limiting
# tetrahedron. The finite calculation retains the old triangles.
function radial_sample(s,t,R; u=1//4,v=1//3)
    P=BigFloat[0 1 0 u 0; 0 0 1 v 0; 0 0 0 1 R*s; 0 0 0 t 0]
    # The limiting triangle area per radial unit is half an edge length.
    limit=boundary_action(P[[1,2,4],1:4])/2
    (;finite=boundary_action(P)/R,limit)
end
function mixed(f,s,t,h)
    (f(s+h,t+h)-f(s+h,t-h)-f(s-h,t+h)+f(s-h,t-h))/(4h^2)
end
end