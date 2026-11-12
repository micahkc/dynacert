model FnAlgorithm
  function sat
    input Real v[3];
    input Real lim;
    output Real y[3];
  protected
    Real n;
  algorithm
    n := 0;
    for i in 1:3 loop
      n := n + v[i]^2;
    end for;
    n := sqrt(n);
    if n > lim then
      y := v*lim/n;
    else
      y := v;
    end if;
  end sat;
  Real x[3](start = {1, 2, 3}, each fixed = true);
  Real u[3];
equation
  u = sat(-x, 1.0);
  der(x) = u;
end FnAlgorithm;
