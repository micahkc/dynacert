model AssertState
  parameter Real m = 1;
  Real x(start = 1, fixed = true);

equation
  der(x) = -x/m;
  assert(x > -10, "bounded");
end AssertState;
