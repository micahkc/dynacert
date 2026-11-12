model MaxExpr
  Real x(start = 1, fixed = true);
  Real y;

equation
  der(x) = -x + 0.1*y;
  y = max(0, x - 0.5);
end MaxExpr;
