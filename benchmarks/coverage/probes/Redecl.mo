model Redecl
  partial model Ctrl
    input Real e;
    output Real u;
  end Ctrl;
  model P
    extends Ctrl;
    parameter Real k = 2;
  equation
    u = -k*e;
  end P;
  replaceable P c constrainedby Ctrl;
  Real x(start = 1, fixed = true);
equation
  c.e = x;
  der(x) = c.u;
end Redecl;
