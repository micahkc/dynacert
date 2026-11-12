// lean_dae / sympy_dae (pinned rumoca-dynacert 0.10.1): any `assert`, even one on parameters
// only, fails with "unsupported-feature:lean-dae-events: when/reinit/pre/sample, time events,
// discrete variables, delays and clocks are not supported" -- the message names no assert.
// Spec coverage row "assert: Decide" (hypothesis in the claim, or a numerical check).
// Seen on: CogniPilot Vehicles.Templates.QuadrotorPlant / FixedWingPlant (assert on
// RigidBody.validParameters(...)), Tests.*, MSL ChuaCircuit, DCPM_Start.
//   rumoca-dynacert-pinned compile AssertRejectedAsEvent.mo --model AssertRejectedAsEvent \
//     --target <rumoca-dynacert>/examples/codegen/lean_dae --output out
// Expected: either a Lean hypothesis `m > 0` (parameter assert) or a dedicated
// "unsupported-feature:lean-dae-assert" message.
model AssertRejectedAsEvent
  parameter Real m = 1;
  Real x(start = 1, fixed = true);
equation
  der(x) = -x/m;
  assert(m > 0, "m must be positive");
end AssertRejectedAsEvent;
