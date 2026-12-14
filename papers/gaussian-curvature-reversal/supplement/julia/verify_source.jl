using LinearAlgebra, DelimitedFiles, Test

function complex_matrix(path)
    data = parse.(BigFloat, readdlm(path, String))
    @test size(data) == (4,8)
    return complex.(data[:,1:4], data[:,5:8])
end

function measurement(line, key)
    result = match(Regex("\\b" * key * " = ([^,)]+)"),line)
    return parse(Complex{BigFloat}, replace(result[1],r"\s"=>""))
end

# Re-difference printed node values. Their precision is lower than that of
# the upstream differences, so explicitly propagate decimal output rounding.
function differences(nodes, h, key)
    values = [measurement(l,key) for l in nodes]
    offsets = [real(measurement(l,"source")) for l in nodes]
    shifts = length(nodes) == 2 ? [-1,1] : [-1,-1//2,1//2,1]
    @test offsets ≈ shifts*h rtol=1e-14
    weights = length(nodes) == 2 ? [1,1] : [-1,16,16,-1] .// 3
    weights = BigFloat.(weights) / h^2
    return sum(weights .* values), 4eps(Float64)*sum(abs.(weights .* values))
end

function design(d)
    return [d[i]*d[j]*(i == j ? 1 : sqrt(big"2.0")) for i in 1:4 for j in i:4]
end

function matrix_fit(A,y)
    coeff = A \ y
    result = zeros(Complex{BigFloat},4,4)
    for (k,(i,j)) in enumerate((i,j) for i in 1:4 for j in i:4)
        result[i,j] = result[j,i] = coeff[k]/(i==j ? 1 : sqrt(big"2.0"))
    end
    return result
end

function check_geometry(root, label, n)
    dir = joinpath(root,label)
    C, fixed, shift = [complex_matrix(joinpath(dir,f*".tsv")) for f in ("leading","fixed","shift")]
    @test norm(C-fixed-shift) < big"1e-65"
    @test 5e10 < norm(fixed)/norm(C) < 7e10
    rows = parse.(BigFloat,readdlm(joinpath(dir,"directions.tsv"),String;skipstart=1))
    nodes = readlines(joinpath(dir,"nodes.txt"))
    directions = [normalize(row[1:4]) for row in eachrow(rows)]
    A = transpose(hcat(design.(directions[1:n])...))
    action = complex.(rows[:,6],rows[:,7])
    gaussian = complex.(rows[:,8],rows[:,9])
    pos = 1
    for (j,row) in enumerate(eachrow(rows))
        count = isnan(row[10]) ? 2 : 4
        subset = nodes[pos:pos+count-1]
        for (name,logged) in (("action",action[j]),("prefactor",gaussian[j]))
            value, err = differences(subset,row[5],name)
            @test abs(value-logged) <= err
            if j == n+1
                println(label," ",name," from nodes ",Float64(real(value))," rounding allowance ",Float64(err))
                @test abs(real(value)) > 100abs(err)
            end
        end
        pos += count
    end
    @test pos == length(nodes)+1
    @test cond(Float64.(A)) ≈ (n==12 ? sqrt(3) : 3.99214904) rtol=1e-7
    fitted = matrix_fit(A,action[1:n])
    P = matrix_fit(A,gaussian[1:n])
    M = C+P
    action_error = norm(fitted-C)/norm(C)
    @test action_error < 1e-14
    modes = eigen(Symmetric(Float64.(real(M))))
    @test count(<(0),modes.values) == 1
    @test modes.values[1] ≈ (n==12 ? -1.51408e-10 : -5.94690e-11) rtol=5e-6
    @test minimum(modes.values[2:end]) > 3e-15
    for j in n+1:length(directions)
        u = directions[j]
        gap = abs(transpose(u)*M*u - (action[j]+gaussian[j]))
        println(label," withheld ",j-n," absolute gap ",Float64(gap))
        @test gap < big"1e-24"
    end
    @test real(action[n+1]) > 1e-13
    @test real(action[n+1]+gaussian[n+1]) < -3e-11
    if n == 12
        @test real(action[end]+gaussian[end]) > 6e-13
        forecast = matrix_fit(A[1:11,:],gaussian[1:11])
        @test abs(transpose(directions[12])*forecast*directions[12]-gaussian[12]) < big"1e-24"
    else
        sensitivity = norm(rows[1:n,10])/minimum(svdvals(Float64.(A)))
        @test sensitivity ≈ 5.94304e-24 rtol=1e-5
        # QR changes the second vector. Its diagonal entry cannot serve as
        # a direct measurement of the original, nonorthogonal control.
        cosine = abs(dot(directions[5],directions[n+1]))
        @test cosine ≈ 0.951392023 rtol=1e-7
        @test abs(gaussian[5]-gaussian[n+1]) > 3e-12
        chart = only(readlines(joinpath(dir,"chart.txt")))
        @test real(measurement(chart,"determinant_change")) ≈ 314.967139 rtol=1e-8
        @test real(measurement(chart,"density_change")) ≈ -314.967139 rtol=1e-8
        @test abs(measurement(chart,"combined_change")) < 7e-27
    end
    println(label," eigenvalues ",modes.values," action error ",Float64(action_error))
    return directions[n+1], modes.vectors[:,1]
end

@testset "Four-face curvature" begin
    root = isempty(ARGS) ? joinpath(@__DIR__,"..","data") : only(ARGS)
    setprecision(BigFloat,256) do
        u,x = check_geometry(root,"0.002",12)
        v,y = check_geometry(root,"0.005",10)
        @test u == v
        @test acosd(abs(dot(x,y))) ≈ 0.588223 atol=1e-5
    end
end
