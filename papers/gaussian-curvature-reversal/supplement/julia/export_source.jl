# Read trusted anchor checkpoints and the corresponding text measurements.
# Run from the assembled source directory. The exported files are plain text.
using DelimitedFiles, LinearAlgebra, Serialization
include("audit_saddle_area_source_modes.jl")

function loglines(path)
    bytes = read(path)
    text = bytes[1:2] == [0xff,0xfe] ?
        transcode(String,ltoh.(reinterpret(UInt16,bytes[3:end]))) : String(bytes)
    return split(replace(text,"\r\n"=>"\n"),'\n')
end

function export_source(checkpoints, logs, dest)
    ispath(dest) && error("Choose a new output directory")
    stem = "endpoint_original_source_complete_four_spin_saddle_area_"
    logpath(name) = joinpath(logs, "SPINFOAM_" * uppercase(stem) * name * ".txt")
    for v in ("0.002","0.005")
        path = joinpath(dest, v)
        mkpath(path)
        anchor = deserialize(joinpath(checkpoints, stem * "response_" * v * ".jls"))
        @assert anchor.faces == [13,29,19,25]
        @assert anchor.v == parse(Float64,v)
        println(v," pivot ",anchor.labels[28],"  H ",size(anchor.response.hessian))
        for (name, matrix) in (("fixed",anchor.spin_covariance),
                               ("shift",anchor.response.geometry_correction),
                               ("leading",anchor.response.area_covariance))
            writedlm(joinpath(path,name*".tsv"), [real(matrix) imag(matrix)])
        end
        filename = v == "0.002" ? "BALANCED_PREDICTOR_" : "SOURCE_FULL_"
        reports = endpoint_read_area_source_checks(logpath(filename * v))
        @assert length(reports) == (v == "0.002" ? 12 : 10)
        extra = v == "0.002" ? ["ORTHOGONAL_SOURCE_", "FACE13_PLUS29_REFERENCE_", "POSITIVE_WITNESS_"] :
            ["ORTHOGONAL_SOURCE_", "MIXED_SOURCE_"]
        controls = [endpoint_read_area_source_check(logpath(tag * v)) for tag in extra]
        open(joinpath(path,"nodes.txt"),"w") do io
            for name in [filename; extra]
                for line in loglines(logpath(name * v))
                    startswith(line,"ENDPOINT COMPLETE FOUR SPIN SADDLE AREA SOURCE NODE ") && println(io,line)
                end
            end
        end
        if v == "0.005"
            chart = only(filter(x -> occursin("SOURCE CHART CHECK",x), loglines(logpath("CHART_COVARIANCE_" * v))))
            write(joinpath(path,"chart.txt"),chart * "\n")
        end
        open(joinpath(path,"directions.tsv"),"w") do f
            println(f,"d1\td2\td3\td4\tstep\taction_re\taction_im\tgaussian_re\tgaussian_im\tstep_change")
            for r in Iterators.flatten((reports,controls))
                @assert r.v == anchor.v && r.faces == anchor.faces
                vals = [r.direction; r.step; real(r.on_shell); imag(r.on_shell); real(r.prefactor); imag(r.prefactor)]
                change = ismissing(r.prefactor_step_change) ? "NaN" : string(r.prefactor_step_change)
                println(f,join(vals,'\t'),'\t',change)
            end
        end
    end
end
if abspath(PROGRAM_FILE) == @__FILE__
    setprecision(BigFloat,256)
    export_source(ARGS...)
end
