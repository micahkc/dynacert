model WhenSample
  Real x(start = 1, fixed = true);
  discrete Real u(start = 0, fixed = true);
equation
  der(x) = -x + u;
  when sample(0, 0.1) then
    u = -0.5*pre(x);
  end when;
end WhenSample;
