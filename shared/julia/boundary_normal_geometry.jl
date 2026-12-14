include("geometry_bank.jl")
using Test
function angle_gram(q,t)
    C=MetricResolution.pc_resolution_gram(q,t)
    L=[-ones(BigFloat,1,3);Matrix{BigFloat}(I,3,3)]
    R=L*(C\L')
    d=Diagonal(1 ./sqrt.(diag(R)))
    d*R*d
end
function shape_data(D,q;second=false)
    S=overlap_micro_state(D.P.base,q)
    fields=Dict{NTuple{4,Int},NamedTuple}()
    for (tet,inc) in S.incidence.neighboring
        length(inc)==1 || continue
        ids=[findfirst(==(Tuple(filter(!=(j),tet))),D.faces) for j in tet]
        h=big"1e-26"
        dg=map(D.Ee) do e
            if !all(in(tet),e)
                return zeros(4,4)
            end
            l,r=copy(q),copy(q)
            l[e]-=h*D.q[e]
            r[e]+=h*D.q[e]
            Float64.((angle_gram(r,tet)-angle_gram(l,tet))/(2h))
        end
        entry=(;ids,G=Float64.(angle_gram(q,tet)),dg)
        if second
            dd=Dict{Tuple{Int,Int},Matrix{Float64}}()
            localids=findall(e->all(in(tet),e),D.Ee)
            for i in localids,j in localids
                i>j && continue
                function offset(s,t)
                    y=copy(q)
                    y[D.Ee[i]]+=s*h*D.q[D.Ee[i]]
                    y[D.Ee[j]]+=t*h*D.q[D.Ee[j]]
                    angle_gram(y,tet)
                end
                dd[(i,j)]=Float64.((offset(1,1)-offset(1,-1)-offset(-1,1)+offset(-1,-1))/(4h*h))
            end
            entry=merge(entry,(;dd))
        end
        fields[tet]=entry
    end
    fields
end
function endpoints(D,cells,q)
    S=overlap_micro_state(cells,q)
    map(D.faces) do f
        p=S.paths[S.problem.face_index[f]].path
        l,i,_=first(p)
        r,_,j=last(p)
        tet(c,a)=Tuple(sort([v for (k,v) in enumerate(S.problem.simplices[c]) if k!=a]))
        (tet(l,i),tet(r,j))
    end
end
function make_shapes(r,geo,out;second=false)
    D=packet_builder(r).D
    shapes=Dict{Tuple{Float64,Float64},NamedTuple}()
    for key in sort(collect(keys(geo)))
        s=MetricResolution.pc_resolution_stationary(D,geo[key].dx)
        shapes[key]=shape_frame(D,s;second)
        println("SHAPES ",key); flush(stdout)
        serialize(out,shapes)
    end
end
function shape_frame(D,s;second=false)
    fs=shape_data(D,s.q;second)
    sets=[endpoints(D,D.P.base,s.q),endpoints(D,D.P.S.cells,s.solved)]
    @test 2length(fs)==length(D.faces)
    @test all(t->haskey(fs,t),Iterators.flatten(Iterators.flatten(sets)))
    info=(;fs,sets)
    if second
        dA=zeros(length(D.faces),length(D.Ee),length(D.Ee))
        for (i,f) in enumerate(D.faces)
            ids=findall(e->all(in(f),e),D.Ee)
            a=pc_packet_area(s.q,f)
            grad=[pc_packet_darea(s.q,f,D.Ee[j]) for j in ids]
            C=Diagonal([D.q[D.Ee[j]] for j in ids])
            dA[i,ids,ids]=C*((ones(BigFloat,3,3)-2I)/(16a)-grad*grad'/a)*C
        end
        info=merge(info,(;dA))
    end
    info
end
if abspath(PROGRAM_FILE)==@__FILE__
    make_shapes(deserialize.(ARGS[1:2])...,ARGS[3];second="second" in ARGS[4:end])
end