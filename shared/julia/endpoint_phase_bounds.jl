using LinearAlgebra

function endpoint_phase_box_deformation(coordinate,radius,direction,strength)
    iszero(strength) && return (;point=coordinate,jacobian=one(Complex{BigFloat}))
    taper=1 .- (coordinate/radius).^2
    bump=prod(taper)
    derivative=[-2coordinate[j]/radius^2*prod(taper[k] for k in eachindex(taper) if k!=j)
        for j in eachindex(taper)]
    displacement=im*strength*radius
    point=coordinate+(displacement*bump)*direction
    jacobian=1+displacement*sum(derivative.*direction)
    return (;point,jacobian)
end

function endpoint_phase_section_log_bound(left,right,origin_pair,radius)
    first=left.first*right.value+left.value*right.first
    second=left.second*right.value+2left.first*right.first+left.value*right.second
    lower=abs(origin_pair)-radius*first
    lower>0 || throw(ArgumentError("a wedge pairing is not separated from zero"))
    return (;lower,hessian=second/lower+(first/lower)^2)
end
