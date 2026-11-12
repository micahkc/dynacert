model Ext
  function f
    input Real x;
    output Real y;
  external "C" y = sin(x);
  end f;
  Real x(start = 1, fixed = true);
equation
  der(x) = -f(x);
end Ext;
