model BoolParam
  parameter Real m = 1;
  Real x(start = 1, fixed = true);
  parameter Boolean flag = true;
equation
  der(x) = -x/m;

end BoolParam;
