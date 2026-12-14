using DelimitedFiles, LinearAlgebra, Serialization

function export_mixture(paths, dest)
    ispath(dest) && error("Choose a new directory")
    bank, tree, roots = deserialize.(paths)
    for u in sort(collect(keys(roots)))
        dir = joinpath(dest, string(u))
        mkpath(dir)
        data, pair, r = bank[u], tree[u], roots[u]
        println((u, r.p, size(data.J)))
        for (name, x) in pairs((A=pair.a.C, B=pair.b.C, W=data.W, J=data.J,
                                gap=r.d, separation=r.v, difference=r.D))
            writedlm(joinpath(dir, "$name.tsv"), [real(x) imag(x)])
        end
    end
end

if abspath(PROGRAM_FILE) == @__FILE__
    length(ARGS) == 4 || error("Supply charts, transfer, secondary response and output directory")
    export_mixture(ARGS[1:3], last(ARGS))
end
