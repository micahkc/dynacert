model MatrixConcat
  parameter Real J[2, 2] = [2, 0.1; 0.1, 2];
  Real w[2](each start = 1, each fixed = true);
equation
  J*der(w) = -w;
end MatrixConcat;
