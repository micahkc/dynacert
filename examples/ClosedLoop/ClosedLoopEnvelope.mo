model ClosedLoopEnvelope "Assumptions for ClosedLoop"
  DynaCert.Assume.Interval c(nominal = 0.2, min = 0.1, max = 0.3);
  DynaCert.Assume.Box x0(nominal = {0, 0}, min = {-0.1, -0.1}, max = {0.1, 0.1});
  DynaCert.Assume.PeakBounded d(bound = 1.0);
  DynaCert.Assume.Reference ref(order = 2, start = 0);
  ClosedLoop plant(c = c.value, x(start = x0.value[1]), v(start = x0.value[2]));
equation
  plant.d = d.y;  // the spec text has connect(d.y, plant.d): valid only if plant.d is a connector (RealInput)
  plant.x_ref = ref.y[1];  plant.v_ref = ref.y[2];  plant.a_ref = ref.y[3];
end ClosedLoopEnvelope;
