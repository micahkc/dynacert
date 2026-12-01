// What we assume and what we require of MassSpringDamper.mo.
// Assume: the disturbance force never exceeds 1 N in size, and the mass starts at rest at x = 0
// (the plant's fixed start values). Require: the mass never moves more than 1 m from rest.
model MassSpringDamperSpec "Position stays within 1 m under any disturbance up to 1 N"
  DynaCert.Assume.PeakBounded d(bound = 1.0) "Disturbance force, |d(t)| <= 1 N";
  MassSpringDamper plant;
  DynaCert.Guarantee.Bound x(limit = 1.0, id = "MSD-1") "Position [m]";
equation
  plant.d = d.y;
  x.u = plant.x;
end MassSpringDamperSpec;
