// Coverage harness for CogniPilot Geodesy (function with protected locals and constants).
model GeodesyTrack
  Real n(start = 0, fixed = true);
  Real ll[2];
equation
  der(n) = 10;
  ll = Geodesy.localNorthEastToLatLon(40.0, -86.9, n, 0.5*n);
end GeodesyTrack;
