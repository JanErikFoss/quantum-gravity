using LinearAlgebra
source=read("audit_overlap_endpoint_real_spin_benchmark.jl",String)
start=first(findfirst("function endpoint_phase_box_deformation",source))
stop=first(findfirst("function endpoint_complete_spin_phase_integral",source))
include_string(Main,source[start:prevind(source,stop)])
r=big"0.5"
direction=normalize(BigFloat[1,-2,3,1])
alpha=big"0.15"
q=BigFloat[1,2,-1,0]/10
for axis in 1:4, sign in (-1,1)
    boundary=copy(q)
    boundary[axis]=sign*r
    @assert endpoint_phase_box_deformation(boundary,r,direction,alpha).point==boundary
end
selected=endpoint_phase_box_deformation(q,r,direction,alpha)
h=big"1e-20"
map(z)=endpoint_phase_box_deformation(z,r,direction,alpha).point
numerical=hcat([(map(q+h*Matrix{BigFloat}(I,4,4)[:,i])-map(q-h*Matrix{BigFloat}(I,4,4)[:,i]))/(2h) for i in 1:4]...)
@assert abs(det(numerical)-selected.jacobian)<big"1e-35"
n=10
i=1:n-1
rule=eigen(SymTridiagonal(zeros(n),i./sqrt.(4i.^2 .-1)))
function integrate(strength)
    total=zero(Complex{BigFloat})
    for index in Iterators.product(fill(1:n,4)...)
        point=BigFloat[rule.values[j] for j in index]*r
        sample=endpoint_phase_box_deformation(point,r,direction,strength)
        value=exp(im*sum(direction.*sample.point)-sum(sample.point.^2)/10)
        total+=prod(j->BigFloat(rule.vectors[1,j])^2,index)*sample.jacobian*value
    end
    return total
end
delta=abs(integrate(alpha)-integrate(zero(alpha)))
@assert delta<big"1e-10"
println("COMPACT PHASE BOX DEFORMATION FIXTURE PASS ",Float64(delta))