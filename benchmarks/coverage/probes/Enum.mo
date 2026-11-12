model Enum
  type Mode = enumeration(fast, slow);
  parameter Mode mode = Mode.fast;
  Real x(start = 1, fixed = true);
equation
  der(x) = if mode == Mode.fast then -2*x else -x;
end Enum;
