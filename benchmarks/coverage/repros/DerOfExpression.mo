// rumoca 0.10.3 (and the pinned 0.10.1): der() of an expression, rather than of a variable, is
// rejected at compile: "[ED019] unsupported Flat semantic owner `derivative expression`".
// MLS 3.7.4 allows der(expr); OpenModelica simulates this model (a + b = 3a, so a' = -a/3).
//   rumoca sim DerOfExpression.mo -m DerOfExpression --t-end 1
model DerOfExpression
  Real a(start = 1, fixed = true);
  Real b;
equation
  b = 2*a;
  der(a + b) = -a;
end DerOfExpression;
