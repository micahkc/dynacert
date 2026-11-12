model ClosedLoopTracking "Guarantees under that envelope"
  extends ClosedLoopEnvelope;
  DynaCert.Guarantee.Bound e(limit = 1.0, id = "REQ-12");
equation
  e.u = plant.x - ref.y[1];
end ClosedLoopTracking;
