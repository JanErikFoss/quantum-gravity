"""
Check the Julia collection with Julia 1.12.3.

    julia --startup-file=no shared/verify.jl
    julia --startup-file=no shared/verify.jl --sources
    julia --startup-file=no shared/verify.jl --assemble PAPER NEW_DIRECTORY

Assembly writes a flat directory for the original research drivers. Keep it
separate from the repository. Only run code and open checkpoints you trust.
"""
module CollectionChecks

using p7zip_jll

const ROOT = normpath(joinpath(@__DIR__, ".."))
const PAPERS = joinpath(ROOT, "papers")

const STUDIES = joinpath(ROOT, "studies")

# Combined papers link to the component calculations in studies/.
function calculation_dirs()
    result = Dict{String,String}()
    for top in (PAPERS, STUDIES), name in readdir(top)
        supp = joinpath(top, name, "supplement")
        any(isdir(joinpath(supp, sub)) for sub in ("julia", "checks")) || continue
        haskey(result, name) && error("Duplicate calculation: $name")
        result[name] = supp
    end
    result
end
paper_names() = sort!(collect(keys(calculation_dirs())))

function inventory()
    files = Dict{String, String}()
    for top in (joinpath(ROOT, "shared"), PAPERS, STUDIES)
        for (dir, _, names) in walkdir(top), name in names
            path = joinpath(dir, name)
            path == (@__FILE__) && continue
            if endswith(name, ".jl") || endswith(name, ".zip")
                files[path] = top != joinpath(ROOT, "shared") ? first(splitpath(relpath(path, top))) : "shared"
            end
        end
    end
    return files
end

function unpack!(dest, archive, owners, owner)
    sevenzip = p7zip_jll.p7zip()
    report = read(`$sevenzip l -slt -ba $archive`, String)
    entries = [m[1] for m in eachmatch(r"(?m)^Path = ([^\r\n]+)", report)]
    isempty(entries) && error("Empty or unreadable archive: $archive")
    for name in entries
        occursin(r"^[A-Za-z0-9_.-]+\.jl$", name) || error("Unexpected entry $name")
        haskey(owners, lowercase(name)) && error("Duplicate source: $name")
        owners[lowercase(name)] = owner
    end
    run(pipeline(`$sevenzip x -y -o$dest $archive`; stdout=devnull))
    all(name -> isfile(joinpath(dest, name)), entries) || error("Incomplete extraction: $archive")
end

function assemble(dest; paper=nothing)
    owners = Dict{String, String}()
    for (path, owner) in inventory()
        isnothing(paper) || owner in ("shared", paper) || continue
        if endswith(path, ".zip")
            # These archives preserve relative paths between research directories.
            # Their supplements give the commands to run after extraction.
            if basename(path) == "local-estimates.zip" ||
               (owner == "einstein-four-wave-interaction" && basename(path) == "controls.zip") ||
               (owner == "graviton-scattering-probe-entanglement-and-binding-energy" &&
                basename(path) in ("controls.zip", "wave-controls.zip", "exterior-controls.zip"))
                sevenzip = p7zip_jll.p7zip()
                run(pipeline(`$sevenzip t $path`; stdout=devnull))
                println("Archive integrity checked separately: ", relpath(path, ROOT))
            else
                unpack!(dest, path, owners, owner)
            end
        else
            name = lowercase(basename(path))
            haskey(owners, name) && error("Duplicate source: $path")
            cp(path, joinpath(dest, basename(path)))
            owners[name] = owner
        end
    end
    return owners
end

# Mirror the documented --local-only mode when scanning the Regge checks.
# Keep the active branch and leave every other condition untouched.
function local_check_tree(node)
    node isa Expr || return node
    if node.head in (:if, :||) && node.args[1] == :("--local-only" in ARGS)
        return node.head == :if ? local_check_tree(node.args[2]) : nothing
    end
    Expr(node.head, map(local_check_tree, node.args)...)
end

function check_sources(dir, owners)
    count = 0
    pattern = r"""\binclude\(\s*(?:\w+\s*,\s*)?(?:joinpath\(\s*(?:@__DIR__|pwd\(\)|ARGS\[1\])\s*,\s*)?"([^"]+\.jl)["]"""
    for name in readdir(dir)
        source = read(joinpath(dir, name), String)
        tree = Meta.parseall(source; filename=name)
        for node in tree.args
            if Meta.isexpr(node, :error) || Meta.isexpr(node, :incomplete)
                error("Invalid Julia syntax in $name: $node")
            end
        end
        if owners[lowercase(name)] == "curved-regge-response" && occursin("--local-only", source)
            source = sprint(Base.show_unquoted, local_check_tree(tree))
        end
        for match in eachmatch(pattern, source)
            dep = match[1]
            isfile(joinpath(dir, dep)) || error("$name needs $dep")
            owners[lowercase(dep)] in ("shared", owners[lowercase(name)]) ||
                error("$name needs $dep from another paper")
            count += 1
        end
    end
    println(length(owners), " unique Julia sources, ", count, " local include references")
end

function run_checks(src)
    checked = String[]
    remaining = String[]
    for name in paper_names()
        supp = calculation_dirs()[name]
        tests = String[]
        for sub in ("checks", "julia")
            dir = joinpath(supp, sub)
            isdir(dir) || continue
            for f in readdir(dir)
                if f in ("runtests.jl", "check_blocks.jl") || occursin(r"^verify_.*\.jl$", f)
                    push!(tests, joinpath(dir, f))
                end
            end
        end
        if name == "coherent-angle-measurement-noise"
            push!(tests, joinpath(src, "test_tetra_angular_noise_floor.jl"))
        end
        if name == "compact-contour-deformation"
            for file in ("endpoint_phase_box_deformation_fixture.jl",
                         "endpoint_phase_section_log_bound_fixture.jl")
                push!(tests, joinpath(src, file))
            end
        end
        if isempty(tests)
            push!(remaining, name)
            continue
        end
        for test in tests
            println("\n", name, " / ", basename(test))
            flush(stdout)
            args = basename(test) == "verify_affine.jl" ? [src] : String[]
            cmd = `$(Base.julia_cmd()) --startup-file=no --history-file=no --threads=1 $test $args`
            run(Cmd(cmd; dir=supp))
        end
        push!(checked, name)
    end
    println("\nStandalone checks passed for ", length(checked), " of ", length(paper_names()), " calculation sets.")
    isempty(remaining) || println("Source checks only: ", join(remaining, ", "))
end

function main(args)
    if length(args) == 3 && first(args) == "--assemble"
        name, dest = args[2:3]
        name in paper_names() || error("No flat calculation set for $name. For nested archives, use the paper’s supplement.")
        ispath(dest) && error("Supply a new directory to avoid stale files.")
        mkdir(dest)
        owners = assemble(abspath(dest); paper=name)
        check_sources(dest, owners)
    else
        isempty(args) || args == ["--sources"] || error("Unknown arguments: $args")
        mktempdir() do src
            owners = assemble(src)
            check_sources(src, owners)
            isempty(args) && run_checks(src)
        end
    end
end

end

if abspath(PROGRAM_FILE) == @__FILE__
    CollectionChecks.main(ARGS)
end
