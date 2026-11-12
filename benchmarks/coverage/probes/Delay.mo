model Delay
  Real x(start = 1, fixed = true);
equation
  der(x) = -delay(x, 0.1);
end Delay;
