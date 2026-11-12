function cora_run(cora_dir, out_dir, files)
% CORA driver for benchmarks/arch/run.py:
%   matlab -batch "cora_run('tools/CORA', 'work', {'a.json','b.json'})"
% For each benchmark: the bound on the output row c over [0, T] (sup c*x, or sup |c*x| for
% 'maxabs'), from the support function of each time-interval reachable set in direction +-c.
% Time is CORA's reach call (tic/toc), excluding MATLAB startup.
addpath(genpath(cora_dir));
for k = 1:numel(files)
    b = jsondecode(fileread(files{k}));
    res = struct('tool', 'CORA', 'name', b.name);
    try
        res = aux_run(b, res);
        res.status = 'ok';
    catch e
        res.status = 'error';
        res.error = getReport(e, 'basic');
    end
    fid = fopen(fullfile(out_dir, [b.name '.cora.json']), 'w');
    fprintf(fid, '%s', jsonencode(res));
    fclose(fid);
    fprintf('%s: %s\n', b.name, res.status);
end
end

function res = aux_run(b, res)
n = b.n; m = b.m;
A = reshape(b.A, n, n);
if m > 0, B = reshape(b.B, n, m); else, B = zeros(n, 1); end
c = reshape(b.C, 1, n);
cvec = reshape(b.c, n, 1);
params.R0 = zonotope(interval(b.x0_lo(:), b.x0_hi(:)));
if m > 0
    params.U = zonotope(interval(b.u_lo(:), b.u_hi(:)));
else
    params.U = zonotope(0);
end
params.tFinal = b.T;
o = b.cora;
options = struct();
if isempty(b.params)
    sys = linearSys('bench', A, B, cvec, c);
    options.linAlg = o.alg;
    if strcmp(o.alg, 'adaptive')
        options.error = o.error;
    else
        options.timeStep = o.timeStep; options.taylorTerms = o.taylorTerms;
        options.zonotopeOrder = o.zonotopeOrder;
    end
    outdir_ = 1;   % reachable sets are output sets (C given)
else
    % A(theta) = A0 + sum theta_i A_i over the parameter box: matrix zonotope
    ps = b.params;
    if ~iscell(ps), ps = num2cell(ps); end
    Ac = A; G = zeros(n, n, numel(ps));
    for i = 1:numel(ps)
        Ai = reshape(ps{i}.A, n, n);
        Ac = Ac + (ps{i}.lo + ps{i}.hi) / 2 * Ai;
        G(:, :, i) = (ps{i}.hi - ps{i}.lo) / 2 * Ai;
    end
    if b.time_varying_params, kind = 'varParam'; else, kind = 'constParam'; end
    sys = linParamSys(matZonotope(Ac, G), B, kind);
    options.timeStep = o.timeStep; options.taylorTerms = o.taylorTerms;
    options.zonotopeOrder = o.zonotopeOrder; options.intermediateTerms = 3;
    options.compTimePoint = false;
    outdir_ = c';  % state sets: project on c
end
t = tic;
R = reach(sys, params, options);
res.time_s = toc(t);
sets = R.timeInterval.set;
bnd = -inf;
for i = 1:numel(sets)
    S = sets{i};
    up = supportFunc(S, outdir_, 'upper');
    if strcmp(b.quantity, 'maxabs')
        up = max(up, supportFunc(S, -outdir_, 'upper'));
    end
    bnd = max(bnd, up);
end
res.bound = bnd;
res.nsets = numel(sets);
res.alg = o.alg;
res.cora = CORAVERSION;
end
