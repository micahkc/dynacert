model ArrayFnPow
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
end ArrayFnPow;
