// A mass on a spring and damper, held at rest by a PD controller, pushed by an outside force d.
// Plain Modelica: nothing here refers to DynaCert. The tutorial (docs/tutorial.md) certifies it.
model MassSpringDamper
  parameter Real m = 1.0 "Mass [kg]";
  parameter Real c = 0.2 "Damping coefficient [N*s/m]";
  parameter Real k = 1.0 "Spring constant [N/m]";
  parameter Real kp = 2.0 "Proportional gain [N/m]";
  parameter Real kd = 0.8 "Derivative gain [N*s/m]";

  input Real d "Disturbance force [N]";

  Real x(start = 0, fixed = true) "Position [m]";
  Real v(start = 0, fixed = true) "Velocity [m/s]";
  Real F "Control force [N]";
equation
  F = -kp*x - kd*v;
  der(x) = v;
  der(v) = (F + d - c*v - k*x) / m;
end MassSpringDamper;
