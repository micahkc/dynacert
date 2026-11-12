model MultiOut
  function f
    input Real x;
    output Real a;
    output Real b;
  algorithm
    a := x;
    b := 2*x;
  end f;
  Real a, b;
  Real x(start = 1, fixed = true);
equation
  (a, b) = f(x);
  der(x) = -b;
end MultiOut;
