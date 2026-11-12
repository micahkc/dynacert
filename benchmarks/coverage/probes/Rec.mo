model Rec
  record P
    Real m = 1;
    Real k = 2;
  end P;
  parameter P p;
  Real x(start = 1, fixed = true);
equation
  der(x) = -p.k/p.m*x;
end Rec;
