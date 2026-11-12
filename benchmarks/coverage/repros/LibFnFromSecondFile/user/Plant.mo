model Plant
  Real x(start = 1, fixed = true);
equation
  der(x) = -Lib.twice(x);
end Plant;
