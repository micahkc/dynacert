// lean_dae / sympy_dae: a Boolean parameter, even an unused one, fails the export with
// "unsupported-feature:lean-dae-scalar:boolean". Every MSL component with a structural flag
// (useSupport, useHeatPort, enableAnimation, ...) carries one, so no MSL example exports.
// Seen on: MSL Rotational.Examples.First, Translational.Examples.SignConvention, MultiBody
// DoublePendulum ("role:discrete_value"), CogniPilot Vehicles.Rdd2.Plant (Boolean record field
// in Avionics).
//   rumoca-dynacert-pinned compile BooleanParameterRejected.mo --model BooleanParameterRejected \
//     --target <rumoca-dynacert>/examples/codegen/lean_dae --output out
// Expected: structural (evaluable) Boolean parameters folded away before rendering; a
// tunable Boolean parameter could be a `Bool` field of Params.
model BooleanParameterRejected
  parameter Boolean useDamping = true;
  parameter Real c = if useDamping then 0.5 else 0;
  Real x(start = 1, fixed = true);
  Real v(start = 0, fixed = true);
equation
  der(x) = v;
  der(v) = -x - c*v;
end BooleanParameterRejected;
