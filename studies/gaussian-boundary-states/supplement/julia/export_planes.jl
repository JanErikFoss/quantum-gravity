# Rebuild the phase-only planes in the fixed spin-and-shape reference chart.
using DelimitedFiles
include("test_spinfoam_continuum_micro_boundary_frame.jl")

function export_planes(destination)
    ispath(destination) && error("Choose a new output directory")
    mkpath(destination)
    T = continuum_fem_setup()
    reg = CappedSpin.grav_mesh_data(BigFloat.(T.L))
    data = CappedSpin.bloch_terms(CappedSpin.bloch_geometry(0.01))
    cal = cap_boost_convention(data, reg)
    for axis in 1:3
        planes = map((4, 8)) do steps
            b = cap_micro_phase_blocks(T, reg, data, cal, 8, axis, 128, steps)
            joint = vcat(im * imag(b.full.spin), b.full.z)
            Z = hcat(b.config, joint)
            writedlm(joinpath(destination, "axis$(axis)_steps$(steps).tsv"), [real(Z); imag(Z)])
            return b.config, joint
        end
        first_plane, second_plane = planes
        seed = cap_micro_squeezed_seed(first_plane...; return_map=true)
        held = cap_micro_apply_seed(seed, second_plane...)
        spectral = cap_micro_common_seed_test(first_plane..., second_plane...)
        println((;axis, held, spectral))
        flush(stdout)
    end
end

if abspath(PROGRAM_FILE) == @__FILE__
    BLAS.set_num_threads(1)
    setprecision(BigFloat, 256)
    export_planes(only(ARGS))
end
