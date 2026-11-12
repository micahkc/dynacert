model TimeEvent
  Real x(start = 1, fixed = true);
equation
  der(x) = -x + (if time > 0.5 then 1 else 0);
end TimeEvent;
