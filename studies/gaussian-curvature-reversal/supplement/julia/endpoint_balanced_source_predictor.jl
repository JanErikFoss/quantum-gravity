include(joinpath(pwd(),"audit_overlap_endpoint_real_spin_benchmark.jl"))
include(joinpath(pwd(),"audit_saddle_area_source_modes.jl"))

function run_balanced_predictor(soft,snapped,domain,frame,response,validation,output)
    directions=endpoint_balanced_four_area_directions()
    reports=endpoint_saddle_area_source_audits(soft,snapped,domain,frame,big"0.005",collect(eachcol(directions));
        local_predictor=true)
    prefactor=endpoint_fit_area_source_form(directions,[report.prefactor.value for report in reports]).matrix
    basis=Matrix{BigFloat}(I,4,4)
    temporary=output*".pending"
    serialize(temporary,(;basis,directions,reports,prefactor))
    mv(temporary,output;force=true)
    endpoint_audit_full_area_source(response,output,validation)
end

run_balanced_predictor(ARGS...)
