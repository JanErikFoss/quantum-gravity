include("test_tetra_coherent_closure_noise.jl")

# Apply each Kronecker factor to its tensor axis to avoid a d^4-by-d^4
# matrix for every second moment.
function projected_frame_product(V,ops,d)
    X=V
    dims=[d,d,d,d,size(V,2)]
    for leg in 1:4
        M=ops[leg]
        isnothing(M) && continue
        axis=5-leg
        p=vcat(axis,setdiff(1:5,[axis]))
        Y=permutedims(reshape(X,dims...),p)
        Z=reshape(M*reshape(Y,d,:),dims[p]...)
        X=reshape(permutedims(Z,invperm(p)),size(V))
    end
    V'*X
end

const angle_outcomes=[(i,l) for i in 1:4 for l in i+1:4]

function tetra_angle_operator_noise(twice_j)
    d=twice_j+1
    V=tetra_operators(twice_j)
    b=frame_vector_moments(twice_j)
    obs=map(angle_outcomes) do a
        sum(projected_frame_product(V,ntuple(i->i in a ? b.m[q] : nothing,4),d) for q in 1:3)
    end
    D=Matrix{Matrix{ComplexF64}}(undef,6,6)
    for (i,a) in pairs(angle_outcomes),(l,c) in pairs(angle_outcomes)
        cross=zeros(ComplexF64,size(V,2),size(V,2))
        for q in 1:3,r in 1:3
            ops=ntuple(4) do t
                t in a ? (t in c ? b.mm[q,r] : b.m[q]) : (t in c ? b.m[r] : nothing)
            end
            cross+=projected_frame_product(V,ops,d)
        end
        D[i,l]=cross-obs[i]*obs[l]
    end
    K=reduce(vcat,[hcat(D[t,:]...) for t in 1:6])
    @test norm(K-K')<1e-11norm(K)
    ev=eigvals(Hermitian(K))
    @test first(ev)>1e-9
    println("TETRA ANGULAR NOISE FLOOR ",(;j=twice_j/2,lower=first(ev),upper=last(ev)))
    first(ev)
end

@testset "product coherent angle noise on the whole invariant space" begin
    for twice_j in (1,2,3,4)
        tetra_angle_operator_noise(twice_j)
    end
end
