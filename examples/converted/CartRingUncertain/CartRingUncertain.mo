// Four identical carts on a closed track, each held at its station by a PD loop and coupled to
// its two neighbours by springs. Each cart's rolling friction is uncertain on its own, so the
// polytope has 2^4 = 16 corners. The ring is symmetric under rotating and reflecting the carts
// (the dihedral group of order 8). dynacert finds this from the vertex matrices with no
// annotation. It then restricts P to the 9-dimensional commutant (36 unknowns in general) and
// solves one LMI per corner orbit: 6 orbits, not 16. The Lean certificate holds one PSD witness
// per orbit. Each other corner gets its witness by congruence (`PSDWitness.ofVertex`), with
// side conditions checked by `decide +kernel`.
//
//   dynacert examples/capabilities/CartRingUncertain.mo structure     # reports the symmetry
//   dynacert examples/capabilities/CartRingUncertain.mo certify lmi
model CartRingUncertain
  parameter Real k = 1.0 "Station spring and PD position gain [1/s2]";
  parameter Real kc = 0.5 "Coupling spring to each neighbour [1/s2]";
  parameter Real kd = 2.0 "PD velocity gain [1/s]";
  parameter Real c1 = 1.0 "Rolling friction, cart 1 [1/s]";
  parameter Real c2 = 1.0 "Rolling friction, cart 2 [1/s]";
  parameter Real c3 = 1.0 "Rolling friction, cart 3 [1/s]";
  parameter Real c4 = 1.0 "Rolling friction, cart 4 [1/s]";
  input Real d1 "Gust on cart 1 [m/s2]";
  input Real d2 "Gust on cart 2 [m/s2]";
  input Real d3 "Gust on cart 3 [m/s2]";
  input Real d4 "Gust on cart 4 [m/s2]";
  Real x1(start = 0, fixed = true) "Station error, cart 1 [m]";
  Real x2(start = 0, fixed = true) "Station error, cart 2 [m]";
  Real x3(start = 0, fixed = true) "Station error, cart 3 [m]";
  Real x4(start = 0, fixed = true) "Station error, cart 4 [m]";
  Real v1(start = 0, fixed = true);
  Real v2(start = 0, fixed = true);
  Real v3(start = 0, fixed = true);
  Real v4(start = 0, fixed = true);
equation
  der(x1) = v1;
  der(x2) = v2;
  der(x3) = v3;
  der(x4) = v4;
  der(v1) = -k*x1 - kd*v1 - c1*v1 + kc*(x4 - x1) + kc*(x2 - x1) + d1;
  der(v2) = -k*x2 - kd*v2 - c2*v2 + kc*(x1 - x2) + kc*(x3 - x2) + d2;
  der(v3) = -k*x3 - kd*v3 - c3*v3 + kc*(x2 - x3) + kc*(x4 - x3) + d3;
  der(v4) = -k*x4 - kd*v4 - c4*v4 + kc*(x3 - x4) + kc*(x1 - x4) + d4;
end CartRingUncertain;
