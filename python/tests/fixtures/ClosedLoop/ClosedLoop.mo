// Fixture for D5/D6/D13 tests (the real example is examples/ClosedLoop/, owned by D2).
// DynaCert 1's ClosedLoop, unmodified plant: no annotations, uncertainty enters through the
// parameter c, the start values, the input d and the reference inputs.
model ClosedLoop
  parameter Real m = 1.0 "Mass [kg]";
  parameter Real c = 0.2 "Damping coefficient [N*s/m]";
  parameter Real k = 1.0 "Spring constant [N/m]";
  parameter Real kp = 2.0 "Proportional gain";
  parameter Real kd = 0.8 "Derivative gain";
  input Real x_ref "Reference position [m]";
  input Real v_ref "Reference velocity [m/s]";
  input Real a_ref "Reference acceleration [m/s2]";
  input Real d "Disturbance force [N]";
  Real x(start = 0, fixed = true) "Position [m]";
  Real v(start = 0, fixed = true) "Velocity [m/s]";
  Real u_ff "Feedforward force [N]";
  Real F "Control force [N]";
equation
  u_ff = m*a_ref + c*v_ref + k*x_ref;
  F = u_ff - kp*(x - x_ref) - kd*(v - v_ref);
  der(x) = v;
  der(v) = (F + d - c*v - k*x) / m;
end ClosedLoop;
