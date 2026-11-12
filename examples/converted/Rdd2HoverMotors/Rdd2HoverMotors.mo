// Rdd2Hover.mo plus the RDD2 motors: first-order thrust lag and the rigid-body gyroscopic coupling
// that the lag keeps the rate loop's ω × Jω feed-forward from cancelling. 16 states.
//
// Everything else (sources, simplifications, disturbance levels) is as in Rdd2Hover.mo. Additions:
//   [QP] Vehicles/Templates/QuadrotorPlant.mo  Motor: der(ω_i) = τ⁻¹(e) (ω_cmd,i − ω_i) with the
//        asymmetric lag τ_up = 0.0125 s, τ_down = 0.025 s; τ⁻¹ ∈ [40, 80] 1/s. Here one symmetric lag
//        at the mean rate tau_inv_mid = ½(1/τ_up + 1/τ_down) = 60 1/s, i.e. τm = 1/60 s, applied to the
//        allocated wrench (the Quad-X allocation is linear and invertible, so lagging the four rotor
//        thrusts equally lags collective thrust and the three body moments equally). The rotor-thrust
//        map Ct ω² is absorbed: the lag is on thrust, not rotor speed.
//   [RA] Vehicles/Rdd2/RateControlAllocator.mo  M_cmd = J kw (ω_sp − ω) + ω × Jω; Euler's equation
//        J ω̇ = M − ω × Jω + c ω. With J = diag(Jxx, Jyy, Jzz), (ω × Jω)/J = (gx q r, gy p r, gz p q),
//        gx = (Jzz − Jyy)/Jxx, gy = (Jxx − Jzz)/Jyy, gz = (Jyy − Jxx)/Jzz.
//   kgyro = 1 is the physical model; kgyro = 0 removes the gyroscopic term from both the plant and
//   the feed-forward (fallback).
//
// Extra states: dT = thrust acceleration − g (lagged collective thrust per mass, deviation from
// hover) and the lagged body angular accelerations ap, aq, ar = M/J.
model Rdd2HoverMotors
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
  parameter Real tau_m = 1/60 "Motor thrust lag [s] [QP 1/tau_inv_mid]";
  parameter Real kgyro = 1 "Gyroscopic coupling scale (1 physical, 0 off)";
  parameter Real gx = (Jzz - Jyy)/Jxx "Gyroscopic coefficient, roll [-]";
  parameter Real gy = (Jxx - Jzz)/Jyy "Gyroscopic coefficient, pitch [-]";
  parameter Real gz = (Jyy - Jxx)/Jzz "Gyroscopic coefficient, yaw [-]";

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
  Real dT(start = 0, fixed = true) "Lagged thrust acceleration minus g [m/s2]";
  Real ap(start = 0, fixed = true) "Lagged roll moment per inertia [rad/s2]";
  Real aq(start = 0, fixed = true) "Lagged pitch moment per inertia [rad/s2]";
  Real ar(start = 0, fixed = true) "Lagged yaw moment per inertia [rad/s2]";
  Real q0 "Quaternion scalar part";
  Real s_x "Outer-loop command, x [m/s2]";
  Real s_y "Outer-loop command, y [m/s2]";
  Real s_z "Outer-loop command, z [m/s2]";
  Real b3x "Thrust axis R ẑ, x";
  Real b3y "Thrust axis R ẑ, y";
  Real b3z "Thrust axis R ẑ, z";
  Real T "Commanded thrust acceleration f · b3 [m/s2]";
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
  der(v_x) = (g + dT)*b3x - dxy*v_x - (dz - dxy)*b3x*vb3 + w_ax;
  der(v_y) = (g + dT)*b3y - dxy*v_y - (dz - dxy)*b3y*vb3 + w_ay;
  der(v_z) = (g + dT)*b3z - g - dxy*v_z - (dz - dxy)*b3z*vb3 + w_az;
  der(qx) = 0.5*(q0*p + qy*r - qz*q);
  der(qy) = 0.5*(q0*q + qz*p - qx*r);
  der(qz) = 0.5*(q0*r + qx*q - qy*p);
  der(dT) = (T - g - dT)/tau_m;
  der(ap) = (kwxy*(-(kR/g)*fby - p) + kgyro*gx*q*r - ap)/tau_m;
  der(aq) = (kwxy*((kR/g)*fbx - q) + kgyro*gy*p*r - aq)/tau_m;
  der(ar) = (kwz*(-2*kpsi*qz - r) + kgyro*gz*p*q - ar)/tau_m;
  der(p) = ap - kgyro*gx*q*r + cp*p + w_p;
  der(q) = aq - kgyro*gy*p*r + cq*q + w_q;
  der(r) = ar - kgyro*gz*p*q + cr*r + w_r;
end Rdd2HoverMotors;
