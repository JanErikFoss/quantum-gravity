module HeldShellCheck

using LinearAlgebra, Test

# The five old placements have independent infinitesimal embeddings.
# The ten old squared lengths are common. No paired transmission is used.
const vertices = collect(1:5)
const edges = [(i,j) for i in vertices for j in i+1:5]
const facets = [setdiff(vertices, [i]) for i in vertices]
const points = [[0,0,0,0], [120,0,0,0], [20,60,0,0],
                [40,0,80,0], [60,40,60,1]]
metric(x,y) = dot(x,y) - 2*x[4]*y[4]
edgesof(f) = [(i,j) for (i,j) in edges if i in f && j in f]
gram(u) = [metric(x,y) for x in u, y in u]
wedge(x,y) = [x[i]*y[j]-x[j]*y[i] for i in 1:4 for j in i+1:4]
side(i,j) = points[j]-points[i]
project(x) = x[2:4]
volume(a,b,c) = dot(project(a), cross(project(b),project(c)))

function exactrank(A)
    B = Rational{BigInt}.(A)
    r = 0
    for j in axes(B,2)
        pivot = findfirst(i -> !iszero(B[i,j]), r+1:size(B,1))
        isnothing(pivot) && continue
        k = r + pivot
        r += 1
        B[[r,k],:] = B[[k,r],:]
        for i in r+1:size(B,1)
            iszero(B[i,j]) && continue
            q = B[i,j]/B[r,j]
            B[i,j:end] .-= q .* B[r,j:end]
        end
    end
    r
end

function placement_rows(u)
    placement = reshape(u[1:60], 4,3,5)
    function change(f,i)
        pos = findfirst(==(i),facets[f])
        pos == 1 ? zeros(Int,4) : placement[:,pos-1,f]
    end
    dside(f,i,j) = change(f,j)-change(f,i)
    dL(i,j) = u[60+findfirst(==((i,j)),edges)]
    rows = Int[]
    for f in vertices, (i,j) in edgesof(facets[f])
        push!(rows, 2*metric(side(i,j),dside(f,i,j))-dL(i,j))
    end
    for (f,g) in edges
        triangle = intersect(facets[f],facets[g])
        1 in triangle && 2 in triangle && continue
        i,j,k = triangle
        x,y = side(i,j),side(i,k)
        for a in (f,g)
            # Both sides of the placed triangle stay in the strict
            # rest hyperplane spanned by its sides and the axial edge.
            push!(rows,volume(x,y,dside(a,i,j)),volume(x,y,dside(a,i,k)))
        end
        area(a) = wedge(dside(a,i,j),y) + wedge(x,dside(a,i,k))
        append!(rows,area(f)-area(g))
    end
    # Freezing ab and three axial contrasts fixes height data.
    # One further squared length fixes the common projected scale.
    push!(rows,dL(1,2))
    append!(rows,[dL(1,i)-dL(2,i) for i in 3:5])
    push!(rows,dL(1,3))
    rows
end

@testset "Strict projected metric and seven transmissions" begin
    for f in facets
        G = gram([side(f[1],j) for j in f[2:4]])
        @test all(det(BigInt.(G[1:k,1:k]))>0 for k in 1:3)
    end
    U = [[0;project(side(1,j))] for j in 3:5]
    @test det(BigInt.(gram(U))) < 0
    @test det(BigInt.(gram([U[2]-U[1],U[3]-U[1]]))) > 0
    A = reduce(hcat,placement_rows.(eachcol(Matrix{Int}(I,70,70))))
    @test size(A) == (105,70)
    @test exactrank(A[1:end-5,:]) == 65
    @test exactrank(A) == 70
    # Negative control. Leave the common projected scale free.
    @test exactrank(A[1:end-1,:]) == 69
end

@testset "Contraction and stationary powers" begin
    heavy = 5*3*6 - 10*3 + 2*3*9 + 9 - 6 - 6
    old = 5*6 + 10*2*2 + 35 + 10 - 5
    @test (heavy,old,heavy+old) == (111,110,221)
    for rays in (0,27)
        @test 9*5+rays-(heavy+2*rays)//2 == -21//2
        @test 47+9+9+35//2+rays-(heavy+old+2*rays)//2 == -28
    end
    @test 45-165//2 != -21//2
    for d in 0:3
        @test 4 - (9-d)//2 - d//2 == -1//2
        @test -21//2 + d//2 + 1//2 + 5 + 1//2 <= -3
    end
end

@testset "Unscaled slices with a moving metric" begin
    # Determinants remain uniform while scaled column norms can diverge.
    for B in (1,4), k in 1:12, m in 1:6
        s = big(2)^k
        delta = 1//big(2)^(m+5)
        # Direct heavy, old, angular coordinates. The second column
        # includes a tangent shift because actual lengths are fixed.
        D = Rational{BigInt}[1 delta B*delta; 1 2 delta; 1 delta 2]
        scales = Diagonal([s,1,s*2^m])
        @test abs(det(D)) > 3
        @test det(scales*D*inv(scales)) == det(D)
        @test (scales*D*inv(scales))[1,2] == s*delta
    end
end

end
