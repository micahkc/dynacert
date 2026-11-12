model DerOfExpr
  Real a(start = 1, fixed = true);
  Real b;
equation
  b = 2*a;
  der(a + b) = -a;
end DerOfExpr;
