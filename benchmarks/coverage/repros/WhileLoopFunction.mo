// rumoca 0.10.3 compile: a function `while` loop whose bound is not known at translation
// time is rejected ("[ED019] unsupported Flat semantic owner `function loop domain`: a
// `while` loop of ... has no translation-time iteration bound"). Reduced from MSL
// Modelica.Blocks.Continuous.Internal.Filter.Utilities.normalizationFactor.findInterval
// (so Modelica.Blocks.Examples.Filter does not compile). The function is pure Modelica.
model WhileLoopFunction
  function halve
    input Real x;
    output Integer n;
  protected
    Real y;
  algorithm
    y := x;
    n := 0;
    while y > 1 loop
      y := y/2;
      n := n + 1;
    end while;
  end halve;
  parameter Real p = 10;
  parameter Integer k = halve(p);
  Real x(start = 1, fixed = true);
equation
  der(x) = -k*x;
end WhileLoopFunction;
