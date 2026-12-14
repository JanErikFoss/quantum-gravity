using LinearAlgebra
source=read("audit_overlap_endpoint_real_spin_benchmark.jl",String)
start=first(findfirst("function endpoint_phase_section_log_bound",source))
stop=first(findfirst("function endpoint_phase_section_hessian_bound",source))
include_string(Main,source[start:prevind(source,stop)])
r=big"0.12"
left=BigFloat[1,2]
right=BigFloat[2,1]
a=BigFloat[0.2,0.1]
b=BigFloat[-0.1,0.3]
bound=endpoint_phase_section_log_bound((;value=norm(left)+r*norm(a),first=norm(a),second=zero(r)),
    (;value=norm(right)+r*norm(b),first=norm(b),second=zero(r)),dot(left,right),r)
for t in range(-r,r;length=20)
    x,y=left+t*a,right+t*b
    p=dot(x,y)
    hessian=2dot(a,b)/p-((dot(a,y)+dot(x,b))/p)^2
    @assert p>=bound.lower && abs(hessian)<=bound.hessian
end
println("NONLINEAR REAL SECTION HESSIAN BOUND FIXTURE PASS")