model Arrays
  parameter Real A[2, 2] = {{-1, 0.5}, {0, -2}};
  parameter Real b[2] = fill(1.0, 2);
  Real x[2](each start = 1, each fixed = true);
  Real y[4];
  Real z[2];
  Real s;
equation
  der(x) = A*x + b*0.1;
  y[1:2] = x.^2;
  y[3:4] = 2*x;
  z = transpose(A)*x;
  s = sum(y) + x*x + cross({x[1], x[2], 0.0}, {0.0, 0.0, 1.0})*{1.0, 1.0, 1.0};
end Arrays;
