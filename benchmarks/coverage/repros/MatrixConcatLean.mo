// lean_dae / sympy_dae: matrix concatenation `[a, b; c, d]` in a parameter binding fails with
// "unsupported-feature:lean-dae-array-builtin:promoted_cat1" (documented in the lean_dae
// README: write {{a, b}, {c, d}}). Simulation is fine.
// Seen on: CogniPilot RigidBody.RigidBody6DOF (J = [ixx, ixy, ixz; ...]), hence all of
// RigidBody.Examples (QuadrotorSIL, RoverPlant, FixedWingPlant).
// Expected: `[ ; ]` of scalars lowered to the same matrix literal as `{{...}}`.
model MatrixConcatLean
  parameter Real a = 2, b = 0.1;
  parameter Real J[2, 2] = [a, b; b, a];
  Real w[2](each start = 1, each fixed = true);
equation
  J*der(w) = -w;
end MatrixConcatLean;
