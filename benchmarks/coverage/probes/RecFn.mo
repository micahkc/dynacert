model RecFn
  record S
    Real a;
    Real b;
  end S;
  function f
    input Real x;
    output S s;
  algorithm
    s := S(a = x, b = 2*x);
  end f;
  S s;
  Real x(start = 1, fixed = true);
equation
  s = f(x);
  der(x) = -s.b;
end RecFn;
