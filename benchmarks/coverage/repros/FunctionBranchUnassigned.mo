// pinned rumoca-dynacert 0.10.1 (lean_dae/sympy_dae; rumoca 0.10.3 simulates it): an if-statement
// in a function whose branches assign the output in different ways -- here one branch
// leaves it to an element-wise loop -- fails with "[ED019] unsupported Flat semantic owner
// `function conditional`: ... leaves output `y` without a definition on some branch".
// Reduced from CogniPilot LLBS.so3Log (Vehicles.Rdd2.WaypointVehicleSystem).
model FunctionBranchUnassigned
  function f
    input Real x;
    output Real y[2];
  algorithm
    if x > 0 then
      y := {x, 2*x};
    else
      for i in 1:2 loop
        y[i] := -x;
      end for;
    end if;
  end f;
  Real x(start = 1, fixed = true);
  Real v[2];
equation
  der(x) = -x;
  v = f(x);
end FunctionBranchUnassigned;
