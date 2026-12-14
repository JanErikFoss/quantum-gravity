"""Rebuild the eight boundary comparisons from the two prescribed directions."""
function rebuild(source, output)
    record = include(joinpath(source, "inputs.jl"))
    mkpath(output)
    files = [joinpath(output, name * ".jls") for name in
             ("directions", "flat", "curved", "regge", "shapes", "moving")]
    any(ispath, files) && error("Choose a fresh output directory.")
    seed, flat, curved, regge, shapes, moving = files
    serialize(seed, record)
    project = dirname(Base.active_project())
    function stage(name, args...)
        script = joinpath(source, name * ".jl")
        println("Running ", name)
        flush(stdout)
        run(`$(Base.julia_cmd()) --startup-file=no --history-file=no --threads=1 -O1 --project=$project $script $args`)
    end
    stage("matched_geometry", seed, flat, "0", ".05", "1", "-1")
    stage("matched_curvature", seed, curved, "-.5", "0", ".5", "1")
    stage("regge_source_bank", seed, regge)
    stage("boundary_normal_geometry", seed, regge, shapes)
    stage("moving_boundary_normals", flat, curved, regge, shapes, moving)
    stage("test_moving_boundary", flat, curved, regge, moving)
    stage("test_joint_boundary", flat, curved, regge, moving)
end

using Serialization
if abspath(PROGRAM_FILE) == @__FILE__
    length(ARGS) == 2 || error("Usage: rebuild_normals.jl source_directory output_directory")
    rebuild(abspath.(ARGS)...)
end
