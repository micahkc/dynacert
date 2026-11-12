// A polytope in the error frame of a tracking loop: `polyhedral` reuses the link proof of the
// `lmi` certificate, so the reference chain is handled the same way.
//
//   dynacert examples/capabilities/TrackedPolyhedral.mo certify
model TrackedPolyhedral
  parameter Real kp = 6.0 "Position gain";
  parameter Real kd = 5.0 "Velocity gain";
  input Real x_ref;
  input Real v_ref;
  input Real a_ref;
  input Real d "Force disturbance";
  Real x(start = 0, fixed = true);
  Real v(start = 0, fixed = true);
  Real e;
  Real ev;
equation
  e = x - x_ref;
  ev = v - v_ref;
  der(x) = v;
  der(v) = a_ref - kp*e - kd*ev + d;
end TrackedPolyhedral;
