model IfNoEventCond
  Real x(start = 1, fixed = true);
  Real y;

equation
  der(x) = -x + 0.1*y;
  y = if noEvent(x < 0) then -x else x;
end IfNoEventCond;
