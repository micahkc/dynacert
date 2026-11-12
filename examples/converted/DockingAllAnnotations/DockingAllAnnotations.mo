// Every linear annotation at once: a reference chain, a disturbance, an uncertain parameter and
// an initial box. The claim covers every drag value, every admissible approach trajectory and
// every start in the box.
//
//   dynacert examples/capabilities/DockingAllAnnotations.mo certify lmi
//   dynacert examples/capabilities/DockingAllAnnotations.mo view tube
model DockingAllAnnotations
  parameter Real m = 1.0 "Normalized mass";
  parameter Real c = 0.4 "Plume and drag coefficient";
  parameter Real kp = 4.0 "Position gain";
  parameter Real kd = 4.0 "Velocity gain";
  input Real x_ref "Approach path [m]";
  input Real v_ref "Approach speed [m/s]";
  input Real a_ref "Approach acceleration [m/s2]";
  input Real d "Thruster error [N]";
  Real x(start = 0, fixed = true) "Position [m]";
  Real v(start = 0, fixed = true) "Velocity [m/s]";
  Real e "Position error [m]";
  Real ev "Velocity error [m/s]";
equation
  e = x - x_ref;
  ev = v - v_ref;
  der(x) = v;
  m*der(v) = m*a_ref + c*v_ref - kp*e - kd*ev - c*v + d;
end DockingAllAnnotations;
