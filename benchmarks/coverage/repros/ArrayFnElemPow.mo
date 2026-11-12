// rumoca 0.10.3: `.^` applied to the result of an array-valued function call fails at
// simulation with EL005 "invalid Solve IR contract: pure-call argument or slot interface is
// invalid" (`sum(f(x))`, `2*f(x)`, `f(x)*f(x)` and `f(x) .* f(x)` all work).
// Seen on: DynaCert 1 QuadrotorFullStack (att_err = sqrt(sum(LieGroups.SO3.Quat.log_map(..).^2))),
// all four of its simulated variants.
//   rumoca sim ArrayFnElemPow.mo -m ArrayFnElemPow --t-end 1
// Expected: v = {x^2, 4x^2, 9x^2}.
model ArrayFnElemPow
  function f
    input Real x;
    output Real y[3];
  algorithm
    y := {x, 2*x, 3*x};
  end f;
  Real x(start = 1, fixed = true);
  Real v[3];
equation
  der(x) = -x;
  v = f(x).^2;
end ArrayFnElemPow;
