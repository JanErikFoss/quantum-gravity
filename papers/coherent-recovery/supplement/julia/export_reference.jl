using LinearAlgebra, DelimitedFiles
include(joinpath(ARGS[1],"audit_slab_overlap_channel.jl"))
function export_reference(output)
    BLAS.set_num_threads(1)
    setprecision(BigFloat,320)
    D=pc_packet_reference(pc24_rational_embedding())
    P=D.P
    n=pcop_uniform(P,:uniform)
    left=findall(t->9 in t,P.boundary)
    right=setdiff(1:length(P.boundary),left)
    @show P.boundary left right
    lib=pcop_library(3;N=76,R=13.,X=Float64.(D.K.X))
    for (label,cells) in zip(("coarse","middle","final"),(P.base,P.F.cells,P.S.cells))
        res=pcop_exact(cells,P.boundary,n,lib,4,3)
        A=pc_witness_operator(res.M,left,right)
        @show label res.total norm(A)
        A=A/norm(A)
        writedlm(joinpath(output,label*".tsv"),[real(A) imag(A)])
        flush(stdout)
    end
    V=pc_channel_geometric_span(D,right,n)
    writedlm(joinpath(output,"tangent.tsv"),[real(V) imag(V)])
end
export_reference(ARGS[2])
