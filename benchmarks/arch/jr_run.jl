# JuliaReach (ReachabilityAnalysis.jl) driver for benchmarks/arch/run.py.
#   julia --project=tools/jl jr_run.jl out_dir bench1.json bench2.json ...
# For each benchmark: the bound on the output row c over [0, T] (sup c·x, or sup |c·x| for
# "maxabs"), from the flowpipe's support function in direction ±c. Each benchmark is solved
# twice; the second (warm) time excludes Julia's compilation and is the one reported.
using ReachabilityAnalysis, LazySets, JSON, LinearAlgebra, SparseArrays

mat(v, r, c) = r == 0 || c == 0 ? zeros(r, c) : Matrix{Float64}(reduce(vcat, [permutedims(Float64.(x)) for x in v]))

function problem(b)
    n, m = b["n"], b["m"]
    A = mat(b["A"], n, n)
    B = mat(b["B"], n, m)
    cvec = Float64.(b["c"])
    X0 = Hyperrectangle(low=Float64.(b["x0_lo"]), high=Float64.(b["x0_hi"]))
    ulo, uhi = Float64.(b["u_lo"]), Float64.(b["u_hi"])
    if any(!=(0.0), cvec)            # affine term: one more input fixed at 1
        B = hcat(B, cvec); ulo = vcat(ulo, 1.0); uhi = vcat(uhi, 1.0); m += 1
    end
    ps = b["params"]
    if !isempty(ps)                  # A(θ) = A0 + Σ θᵢ Aᵢ, θ ∈ box: the interval-matrix hull
        lo, hi = copy(A), copy(A)
        for p in ps
            Ai = mat(p["A"], n, n)
            a, z = p["lo"] .* Ai, p["hi"] .* Ai
            lo .+= min.(a, z); hi .+= max.(a, z)
        end
        A = IntervalMatrix(lo, hi)
    end
    if m == 0
        sys = isempty(ps) ? LinearContinuousSystem(sparse(A)) : LinearContinuousSystem(A)
    else
        U = Hyperrectangle(low=ulo, high=uhi)
        sys = isempty(ps) ? ConstrainedLinearControlContinuousSystem(sparse(A), B, Universe(n), U) :
              ConstrainedLinearControlContinuousSystem(Matrix(A), ReachabilityAnalysis.IntervalArithmetic.interval.(B), Universe(n), U)
    end
    return InitialValueProblem(sys, X0), isempty(ps)
end

function run_one(b)
    prob, plain = problem(b)
    c = Float64.(b["C"][1])
    T = Float64(b["T"])
    o = b["jr"]
    δ = Float64(o["delta"])
    dirs = b["quantity"] == "maxabs" ? [c, -c] : [c]
    if plain
        alg = LGG09(δ=δ, template=dirs, sparse=true, cache=true)
    else
        alg = ASB07(δ=δ, max_order=Int(get(o, "max_order", 10)))
    end
    bound = NaN; times = Float64[]
    for k in 1:2
        t = @elapsed begin
            sol = solve(prob, T=T, alg=alg)
            bound = maximum(maximum(ρ(d, R) for d in dirs) for R in sol)
        end
        push!(times, t)
    end
    return Dict{String,Any}("tool" => "JuliaReach", "alg" => string(nameof(typeof(alg))), "delta" => δ,
                "bound" => bound, "time_s" => times[2], "time_first_s" => times[1],
                "status" => "ok")
end

out = ARGS[1]
for f in ARGS[2:end]
    b = JSON.parsefile(f)
    name = b["name"]
    res = try
        run_one(b)
    catch e
        Dict{String,Any}("tool" => "JuliaReach", "status" => "error", "error" => sprint(showerror, e)[1:min(end, 2000)])
    end
    res["name"] = name
    res["versions"] = Dict("julia" => string(VERSION),
                           "ReachabilityAnalysis" => string(pkgversion(ReachabilityAnalysis)))
    open(joinpath(out, "$(name).jr.json"), "w") do io
        JSON.print(io, res, 1)
    end
    println("$(name): $(res["status"]) bound=$(get(res, "bound", NaN)) t=$(get(res, "time_s", NaN))")
    flush(stdout)
end
