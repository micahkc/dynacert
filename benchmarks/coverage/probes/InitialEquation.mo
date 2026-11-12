model InitialEquation
  Real x;
initial equation
  x = 1;
equation
  der(x) = -x;
end InitialEquation;
