// The RDD2 hover claim (docs/decisions.md, "First end-to-end target"): the plant Rdd2Hover.mo,
// unmodified, under peak-bounded disturbances at 3 % of the planar full level, starting at hover
// (the plant's fixed start values, all zero, are part of the claim).
model Rdd2HoverSpec "RDD2 hover: position and tilt bounds under gust and torque disturbances"
  DynaCert.Assume.PeakBounded gust[3](each bound = 0.03) "Gust acceleration, |w_a,i| <= 0.03 m/s2";
  DynaCert.Assume.PeakBounded torque[3](each bound = 0.15) "Torque disturbance, |w_w,i| <= 0.15 rad/s2";
  Rdd2Hover plant;
  DynaCert.Guarantee.Bound ex(limit = 0.15, id = "RDD2-1") "Position error x [m]";
  DynaCert.Guarantee.Bound ey(limit = 0.15, id = "RDD2-2") "Position error y [m]";
  DynaCert.Guarantee.Bound ez(limit = 0.05, id = "RDD2-3") "Position error z [m]";
  DynaCert.Guarantee.Bound qx(limit = 0.02, id = "RDD2-4") "Quaternion vector part x (about roll/2)";
  DynaCert.Guarantee.Bound qy(limit = 0.02, id = "RDD2-5") "Quaternion vector part y (about pitch/2)";
equation
  plant.w_ax = gust[1].y;
  plant.w_ay = gust[2].y;
  plant.w_az = gust[3].y;
  plant.w_p = torque[1].y;
  plant.w_q = torque[2].y;
  plant.w_r = torque[3].y;
  ex.u = plant.e_x;
  ey.u = plant.e_y;
  ez.u = plant.e_z;
  qx.u = plant.qx;
  qy.u = plant.qy;
end Rdd2HoverSpec;
