// pinned rumoca-dynacert 0.10.1 (lean_dae/sympy_dae): an Integer array literal where a Real
// array is expected is not promoted: "[ED020] canonical DAE construction rejected an invalid
// operation: expression type mismatch: expected Real, found Integer". Modelica promotes
// Integer to Real implicitly (MLS 10.6.13). Writing {0.0, 0.0, 1.0} works.
//   rumoca-dynacert-pinned compile IntegerArrayPromotion.mo --model IntegerArrayPromotion \
//     --target <rumoca-dynacert>/examples/codegen/lean_dae --output out
model IntegerArrayPromotion
  Real x[3](each start = 1, each fixed = true);
  Real s;
equation
  der(x) = -x;
  s = cross(x, {0, 0, 1})*{1, 1, 1};
end IntegerArrayPromotion;
