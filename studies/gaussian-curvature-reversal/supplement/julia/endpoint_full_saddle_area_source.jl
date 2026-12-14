using LinearAlgebra, Serialization
include(joinpath(pwd(),"audit_overlap_endpoint_real_spin_benchmark.jl"))

function complete_source_response(soft,snapped,domain,frame,destination)
    first=BigFloat[-0.5519373586644857,0.21497560165373988,-0.5229406496042137,0.6129304363429886]
    second=BigFloat[-0.2475509092127297,-0.8465429452750068,-0.15340039947936365,0.4455916365829135]
    basis=Matrix(qr(hcat(first,second,BigFloat[1,0,0,0],BigFloat[0,1,0,0])).Q)
    entries=[(i,j) for i in 1:4 for j in i:4]
    directions=[i==j ? basis[:,i] : normalize(basis[:,i]+basis[:,j]) for (i,j) in entries]
    reports=endpoint_saddle_area_source_audits(soft,snapped,domain,frame,big"0.05",directions)
    function quadratic_form(values)
        form=zeros(Complex{BigFloat},4,4)
        for ((i,j),value) in zip(entries,values)
            i==j && (form[i,i]=value)
        end
        for ((i,j),value) in zip(entries,values)
            i==j && continue
            form[i,j]=form[j,i]=value-(form[i,i]+form[j,j])/2
        end
        return form
    end
    action=quadratic_form([report.action.value for report in reports])
    prefactor=quadratic_form([report.prefactor.value for report in reports])
    deviation=maximum(abs(report.action.value-report.predicted) for report in reports)
    coordinates=transpose(basis)*normalize(second)
    measured=complex(big"-3.2650879025624474e-11",big"4.4189607574593033e-13")
    orthogonal_error=abs(transpose(coordinates)*prefactor*coordinates-measured)
    combined=action+prefactor
    eigenvalues=eigvals(Symmetric(Float64.(real.(combined))))
    serialize(destination,(;basis,entries,reports,action,prefactor,combined,deviation,eigenvalues,orthogonal_error))
    println("FULL AREA SOURCE RESPONSE ",(;eigenvalues,maximum_action_check=Float64(deviation),orthogonal_error=Float64(orthogonal_error)))
    @assert orthogonal_error<big"1e-24"
end

complete_source_response(ARGS...)
