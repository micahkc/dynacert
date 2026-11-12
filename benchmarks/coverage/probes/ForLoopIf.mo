model ForLoopIf
  Real x(start = 1, fixed = true);
  Real y;
  Real z[2];
equation
  der(x) = -x + 0.1*y;
  for i in 1:2 loop
    z[i] = if noEvent(x < i) then x else 0;
  end for;
  y = z[1] + z[2];
end ForLoopIf;
