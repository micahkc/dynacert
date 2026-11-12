model RecVar
  record S
    Real a;
    Real b;
  end S;
  S s;
  Real x(start = 1, fixed = true);
equation
  s.a = x;
  s.b = 2*x;
  der(x) = -s.b;
end RecVar;
