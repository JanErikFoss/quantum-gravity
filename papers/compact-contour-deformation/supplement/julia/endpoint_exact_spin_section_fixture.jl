include(joinpath(pwd(), "audit_endpoint_exact_spin_slice.jl"))
function section_sample(coords)
    z, w = coords
    weight = exp(-z^2/2-w^2+big"0.8"*z*w+big"0.3"*z^3+big"0.7"*im*z)
    return (; weight, boost=[z^2+im*z+w, z*w+w^2])
end
radii = (big"0.7", big"0.59")
depth = big"0.2"
base = Complex{BigFloat}[0,0]
direct = integrate_exact_spin_section(section_sample,base,radii,zero(depth),24)
moved = integrate_exact_spin_section(section_sample,base,radii,depth,24)
function omitted(coords)
    z,w=coords
    value=section_sample(coords)
    tangential=1-(w/radii[2])^2
    wrong=radii[1]/(radii[1]-2im*depth*tangential*real(z)/radii[1])
    return merge(value,(;weight=value.weight*wrong))
end
incorrect = integrate_exact_spin_section(omitted,base,radii,depth,24)
println((; amplitude_error=Float64(abs(moved.amplitude/direct.amplitude-1)),
    mean_error=Float64(norm(moved.mean-direct.mean)), covariance_error=Float64(norm(moved.covariance-direct.covariance)),
    missing_jacobian_error=Float64(abs(incorrect.amplitude/direct.amplitude-1))))
@assert abs(moved.amplitude/direct.amplitude-1)<1e-13
@assert norm(moved.covariance-direct.covariance)<1e-13
@assert abs(incorrect.amplitude/direct.amplitude-1)>1e-2

cache = Dict()
nested_sample(z) = get!(() -> section_sample(z), cache, z)
for order in (2,4,8,16)
    rule = nested_section_rule(order)
    @assert abs(sum(rule.weights)-1)<1e-65
    @assert abs(sum(rule.weights .* rule.nodes.^2)-1/big"3")<1e-65
    @assert all(>(0), rule.weights)
    straight = integrate_exact_spin_section(nested_sample,base,radii,zero(depth),order; quadrature=nested_section_rule)
    bend = integrate_exact_spin_section(nested_sample,base,radii,depth,order; quadrature=nested_section_rule)
    @assert length(cache)==(order+1)^2+(order-1)^2
    println((; order, exact_nodes=length(cache), relative_amplitude_error=Float64(abs(bend.amplitude/straight.amplitude-1)),
        covariance_error=Float64(norm(bend.covariance-straight.covariance))))
    if order == 16
        @assert abs(direct.amplitude/bend.amplitude-1)<1e-10
        @assert norm(direct.covariance-bend.covariance)<1e-9
    end
end
gauss_cache = Dict()
gauss_sample(z) = get!(() -> section_sample(z), gauss_cache, z)
for order in (2,4,8,16)
    straight = integrate_exact_spin_section(gauss_sample,base,radii,zero(depth),order)
    bend = integrate_exact_spin_section(gauss_sample,base,radii,depth,order)
    println((; quadrature = :gauss, order, exact_nodes=length(gauss_cache),
        relative_amplitude_error=Float64(abs(bend.amplitude/straight.amplitude-1)),
        covariance_error=Float64(norm(bend.covariance-straight.covariance)),
        relative_reference_error=Float64(abs(bend.amplitude/direct.amplitude-1))))
end