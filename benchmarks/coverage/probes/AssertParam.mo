model AssertParam
  parameter Real m = 1;
  Real x(start = 1, fixed = true);

equation
  der(x) = -x/m;
  assert(m > 0, "m positive");
end AssertParam;
