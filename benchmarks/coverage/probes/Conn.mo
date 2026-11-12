model Conn
  connector Pin
    Real v;
    flow Real i;
  end Pin;
  model R
    parameter Real r = 1;
    Pin p, n;
  equation
    p.v - n.v = r*p.i;
    p.i + n.i = 0;
  end R;
  model C
    parameter Real c = 1;
    Pin p, n;
    Real v(start = 1, fixed = true);
  equation
    v = p.v - n.v;
    c*der(v) = p.i;
    p.i + n.i = 0;
  end C;
  model G
    Pin p;
  equation
    p.v = 0;
  end G;
  R r;
  C cap;
  G g;
equation
  connect(r.p, cap.p);
  connect(r.n, cap.n);
  connect(cap.n, g.p);
end Conn;
