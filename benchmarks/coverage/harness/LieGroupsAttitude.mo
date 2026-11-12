// Coverage harness for CogniPilot LieGroups (functions with algorithm sections, if-statements,
// array slices, nested calls): quaternion attitude driven by a fixed body rate, with the
// SO(3) and SE_2(3) log maps as outputs.
model LieGroupsAttitude
  parameter Real w[3] = {0.1, -0.2, 0.3};
  Real q[4](start = {1, 0, 0, 0}, each fixed = true);
  Real R[3, 3];
  Real v[3] "SO(3) log of q";
  Real xi[9] "SE_2(3) log of {0, 0, q}";
  Real qe[4] "exp(log(q))";
equation
  der(q) = LieGroups.SO3.Quat.kinematics(q, w);
  R = LieGroups.SO3.Quat.to_DCM(q);
  v = LieGroups.SO3.Quat.log_map(q);
  qe = LieGroups.SO3.Quat.exp_map(v);
  xi = LieGroups.SE23.Quat.log_map(cat(1, {0, 0, 0}, {0, 0, 0}, q));
end LieGroupsAttitude;
