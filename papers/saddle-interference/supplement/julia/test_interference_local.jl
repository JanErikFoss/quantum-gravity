include("matrix_density.jl")
include("test_interference_means.jl")
function local_match(record,bank,folders,tree,loops)
    BLAS.set_num_threads(1)
    b=packet_builder(record)
    sample=b.prepare(record.u)
    shifts=zeros(ComplexF64,24,2,2)
    @testset "First and second fluctuation derivatives" begin
        for side in (1,2)
            stage=sample.aligned.stages[side]
            (;C,P)=stage_model(b,sample,stage)
            old,A=bank[0.].charts[side]
            @test P.areas==old.areas && P.widths==old.widths && norm(C.M.G'*A.X)<1e-10
            density=overlap_cached_measure(stage.S,C.M,C.P;components=true)
            for (k,folder) in enumerate(folders), j in 1:24
                row=deserialize(joinpath(folder,"side$(side)_$(j).jls"))
                pts=row.results[end-3:end]
                @test row.j==j && row.side==side && all(r->r.i==j,pts)
                ref=sum(density(row.x0))
                v=[r.ld+(sum(density(r.x))-ref) for r in pts]
                shifts[j,side,k]=sum(z/r.s for (z,r) in zip(v,pts))/4
                second=sum(z/r.s^2 for (z,r) in zip(v,pts))/2
                @test abs(second-sum(M[j,j] for M in loops[k].parts[side]))<1e-8
            end
            err=norm(shifts[:,side,1]-shifts[:,side,2])
            println("GRADIENT ",(;side,err,size=norm(shifts[:,side,2])))
            @test err<1e-7
        end
        a,b0=tree[0.].a,tree[0.].b
        for (k,r) in enumerate(loops)
            d=a.root.mean[end-23:end]-b0.root.mean[end-23:end]+shifts[:,1,k]-shifts[:,2,k]
            matchmeans(a.C+sum(r.parts[1]),b0.C+sum(r.parts[2]),d,bank[0.].W,bank[0.].J,k)
        end
    end
end
local_match(deserialize.(ARGS[1:2])...,ARGS[3:4],deserialize(ARGS[5]),deserialize.(ARGS[6:7]))