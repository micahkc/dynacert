// CogniPilot RDD2 quadrotor holding hover under a continuous version of its log-linear controller,
// on the Quadrotor3D.mo structure (same states, chart and nonlinearities); only the numbers, linear
// drag and rate damping are RDD2's. This file is the plant only: the assumptions (disturbance
// levels) and guarantees live in the spec, Rdd2HoverSpec.mo.
//
// Sources (CogniPilot modelica_models, copy at
// ~/Research/development/backstepping/cognipilot/modelica_models, commit efc2300 = rdd2 5b6b849 + WIP):
//   [P]  Vehicles/Rdd2/Plant.mo                   mass 2.0 kg, gravity 9.80665, inertia diag
//                                                 {0.0216667, 0.0216667, 0.04} kg m²
//   [QP] Vehicles/Templates/QuadrotorPlant.mo     linear_drag {0.12, 0.12, 0.18} N/(m/s) (body axes),
//                                                 rate_damping = 4 S arm {Cl_p, Cm_q, Cn_r}
//                                                 = 4·0.1·0.25·{−0.2, −0.2, −0.1} N m s
//   [LL] Control/Multirotor/LogLinear/package.mo  Controller defaults positionGain_s2 {1.5, 1.5, 2.0},
//                                                 velocityGain_s {2.2, 2.2, 2.5}
//   [RL] Vehicles/Rdd2/LogLinearController.mo     attitudeGain {2.0, 2.0, 1.0} 1/s
//   [RA] Vehicles/Rdd2/RateControlAllocator.mo    rateGain {20, 20, 10} 1/s, moment
//                                                 M = J k (ω_sp − ω) + ω × Jω  (RateLoop.bodyMoment)
//
// States, frames and chart as in Quadrotor3D.mo: position errors e, velocity errors v (world, z up),
// quaternion vector part (qx, qy, qz) with q0 = √(1 − |q_v|²), body rates (p, q, r).
//
// Plant:
//   ė = v
//   v̇ = T b3 − g ẑ − (1/m) R D Rᵀ v + w_a,   D = diag(dxy, dxy, dz) body-axis linear drag [QP]
//       with R D Rᵀ = dxy I + (dz − dxy) b3 b3ᵀ (exact, since D is axisymmetric)
//   q̇_v = ½ (q0 ω + q_v × ω)
//   ω̇ = kw (ω_cmd − ω) + (c/J) ω + w_ω        (rate loop [RA]; its ω × Jω feed-forward cancels the
//                                              rigid-body gyroscopic term exactly; c = rate damping [QP])
// Controller (continuous; world-frame outer loop as in Quadrotor3D):
//   s = Kp e + Kv v,  f = −s + g ẑ,  T = f · b3,  ω_cmd,xy = (kR/g)(ẑ × Rᵀ f)_xy,  ω_cmd,z = −2 kψ qz
// Linearized this is the log-linear controller [LL]: SO(3)-log attitude law ω_sp = J_l(ξ) K ξ ≈ K ξ,
// tilt setpoint along f, thrust |f| ≈ f · b3.
//
// Not modelled (the certificate does not cover them): the sampled, clipped position integral
// (integralGain 0.05), the 0.3 g feedback-acceleration limiter, sampling of the rate loop
// (1600 Hz) and guidance (200 Hz), motor lag (see Rdd2HoverMotors.mo), quadratic drag
// ½ ρ V CdA v, ground contact, moment clipping, and reference tracking. Trim: the controller's
// thrustTrim 19.6 N with design gravity 9.8 [RL] differs from m g = 19.6133 N [P] by 0.0133 N
// (0.0067 m/s², under 7 % of the gust bound); here trim = m g so hover is the origin.
//
// Disturbance levels are not part of the plant: Rdd2HoverSpec.mo assumes them (PeakBounded blocks),
// at 3 % of the planar full level, |w_a,i| <= 0.03 m/s2 and |w_w,i| <= 0.15 rad/s2. History
// (DynaCert 1, 2026-11-11): Quadrotor3D's 10 % and the 8 % fallback do not close (the compose region
// runs away, LMI infeasible); the search closes at 4 % but exact rounding fails there (no slack),
// and 4.5 % does not close. The reason is RDD2's slow tilt loop (attitudeGain 2 1/s against
// position/velocity gains 1.5/2.2): the linearization's slowest mode is -0.53 +- 1.84i 1/s
// (zeta ~ 0.28); Quadrotor3D's tilt loop runs at 10 rad/s with Kp = Kv = 4.
model Rdd2Hover
  parameter Real g = 9.80665 "Gravity [m/s2] [P]";
  parameter Real m = 2.0 "Mass [kg] [P]";
  parameter Real Jxx = 0.02166666666666667 "Inertia xx [kg m2] [P]";
  parameter Real Jyy = 0.02166666666666667 "Inertia yy [kg m2] [P]";
  parameter Real Jzz = 0.04000000000000001 "Inertia zz [kg m2] [P]";
  parameter Real Kpxy = 1.5 "Horizontal position gain [1/s2] [LL positionGain_s2]";
  parameter Real Kpz = 2.0 "Vertical position gain [1/s2] [LL positionGain_s2]";
  parameter Real Kvxy = 2.2 "Horizontal velocity gain [1/s] [LL velocityGain_s]";
  parameter Real Kvz = 2.5 "Vertical velocity gain [1/s] [LL velocityGain_s]";
  parameter Real kR = 2.0 "Tilt (roll/pitch attitude) gain [1/s] [RL attitudeGain]";
  parameter Real kpsi = 1.0 "Yaw attitude gain [1/s] [RL attitudeGain]";
  parameter Real kwxy = 20.0 "Roll/pitch rate-loop gain [1/s] [RA rateGain]";
  parameter Real kwz = 10.0 "Yaw rate-loop gain [1/s] [RA rateGain]";
  parameter Real dxy = 0.12/m "Horizontal body-axis linear drag per mass [1/s] [QP linear_drag]";
  parameter Real dz = 0.18/m "Vertical body-axis linear drag per mass [1/s] [QP linear_drag]";
  parameter Real cp = 4*0.1*0.25*(-0.2)/Jxx "Roll rate damping per inertia [1/s] [QP rate_damping]";
  parameter Real cq = 4*0.1*0.25*(-0.2)/Jyy "Pitch rate damping per inertia [1/s] [QP rate_damping]";
  parameter Real cr = 4*0.1*0.25*(-0.1)/Jzz "Yaw rate damping per inertia [1/s] [QP rate_damping]";

  input Real w_ax "Gust, x [m/s2]";
  input Real w_ay "Gust, y [m/s2]";
  input Real w_az "Gust, z [m/s2]";
  input Real w_p "Roll torque disturbance [rad/s2]";
  input Real w_q "Pitch torque disturbance [rad/s2]";
  input Real w_r "Yaw torque disturbance [rad/s2]";

  Real e_x(start = 0, fixed = true) "Position error, x [m]";
  Real e_y(start = 0, fixed = true) "Position error, y [m]";
  Real e_z(start = 0, fixed = true) "Position error, z [m]";
  Real v_x(start = 0, fixed = true) "Velocity error, x [m/s]";
  Real v_y(start = 0, fixed = true) "Velocity error, y [m/s]";
  Real v_z(start = 0, fixed = true) "Velocity error, z [m/s]";
  Real qx(start = 0, fixed = true) "Quaternion vector part, x (≈ roll/2)";
  Real qy(start = 0, fixed = true) "Quaternion vector part, y (≈ pitch/2)";
  Real qz(start = 0, fixed = true) "Quaternion vector part, z (≈ yaw/2)";
  Real p(start = 0, fixed = true) "Body roll rate [rad/s]";
  Real q(start = 0, fixed = true) "Body pitch rate [rad/s]";
  Real r(start = 0, fixed = true) "Body yaw rate [rad/s]";
  Real q0 "Quaternion scalar part";
  Real s_x "Outer-loop command, x [m/s2]";
  Real s_y "Outer-loop command, y [m/s2]";
  Real s_z "Outer-loop command, z [m/s2]";
  Real b3x "Thrust axis R ẑ, x";
  Real b3y "Thrust axis R ẑ, y";
  Real b3z "Thrust axis R ẑ, z";
  Real T "Thrust acceleration f · b3 [m/s2]";
  Real fbx "Desired force in the body frame, x [m/s2]";
  Real fby "Desired force in the body frame, y [m/s2]";
  Real vb3 "Velocity along the thrust axis b3 · v [m/s]";
equation
  q0 = sqrt(1 - qx^2 - qy^2 - qz^2);
  s_x = Kpxy*e_x + Kvxy*v_x;
  s_y = Kpxy*e_y + Kvxy*v_y;
  s_z = Kpz*e_z + Kvz*v_z;
  b3x = 2*(qx*qz + q0*qy);
  b3y = 2*(qy*qz - q0*qx);
  b3z = 1 - 2*(qx^2 + qy^2);
  T = -s_x*b3x - s_y*b3y + (g - s_z)*b3z;
  // (Rᵀ f)_x = b1 · f and (Rᵀ f)_y = b2 · f with the first two columns of R
  fbx = -s_x*(1 - 2*(qy^2 + qz^2)) - s_y*2*(qx*qy + q0*qz) + (g - s_z)*2*(qx*qz - q0*qy);
  fby = -s_x*2*(qx*qy - q0*qz) - s_y*(1 - 2*(qx^2 + qz^2)) + (g - s_z)*2*(qy*qz + q0*qx);
  vb3 = b3x*v_x + b3y*v_y + b3z*v_z;
  der(e_x) = v_x;
  der(e_y) = v_y;
  der(e_z) = v_z;
  der(v_x) = T*b3x - dxy*v_x - (dz - dxy)*b3x*vb3 + w_ax;
  der(v_y) = T*b3y - dxy*v_y - (dz - dxy)*b3y*vb3 + w_ay;
  der(v_z) = T*b3z - g - dxy*v_z - (dz - dxy)*b3z*vb3 + w_az;
  der(qx) = 0.5*(q0*p + qy*r - qz*q);
  der(qy) = 0.5*(q0*q + qz*p - qx*r);
  der(qz) = 0.5*(q0*r + qx*q - qy*p);
  der(p) = kwxy*(-(kR/g)*fby - p) + cp*p + w_p;
  der(q) = kwxy*((kR/g)*fbx - q) + cq*q + w_q;
  der(r) = kwz*(-2*kpsi*qz - r) + cr*r + w_r;
end Rdd2Hover;
