package DynaCert "DynaCert specification library: assumptions about a plant's environment and guarantees to certify"

  package Types "Choices for simulating a spec"
    constant Real pi = 3.14159265358979323846;

    type Value = enumeration(
        Nominal "the nominal value",
        Min "the lower end",
        Max "the upper end") "Value a constant assumption takes when the spec is simulated";

    type Signal = enumeration(
        Nominal "the nominal signal (zero, or the midpoint of the interval)",
        Step "a step to the bound at startTime",
        Sine "a sine of amplitude equal to the bound",
        Square "a square wave between the bounds") "Test signal a signal assumption outputs when the spec is simulated";

    type Distribution = enumeration(
        Uniform "uniform on the set",
        Vertices "uniform on the corners of the set",
        Normal "normal around the nominal value with 3 sigma at the bound, truncated to the set")
      "Sampling law for Monte Carlo runs (untrusted; the claim is about every member of the set)";

    annotation(Documentation(info = "<html><p>Simulation and sampling choices. None of them changes the meaning of a block in the claim.</p></html>"));
  end Types;

  package Interfaces "Connectors, so block outputs connect to plant RealInput connectors"
    connector RealInput = input Real "Real input connector";
    connector RealOutput = output Real "Real output connector";
  end Interfaces;

  package Assume "Assumptions: what the environment provides (stated, not verified)"

    block Interval "For every constant value in [min, max]"
      parameter Real min "Lower end of the interval";
      parameter Real max "Upper end of the interval";
      parameter Real nominal = (min + max) / 2 "Nominal value";
      parameter DynaCert.Types.Value at = DynaCert.Types.Value.Nominal "Value used when simulated";
      parameter DynaCert.Types.Distribution distribution = DynaCert.Types.Distribution.Uniform "Monte Carlo sampling law";
      final parameter Real value = if at == DynaCert.Types.Value.Min then min elseif at == DynaCert.Types.Value.Max then max else nominal "The assumed value (bind a plant parameter to it)"
        annotation(__Dynacert(kind = "Assume.Interval", version = "0.1.0"));
      annotation(__Dynacert(kind = "Assume.Interval", version = "0.1.0"));
    end Interval;

    block VaryingInterval "For every signal c(t) staying in [min, max]"
      parameter Real min "Lower end of the interval";
      parameter Real max "Upper end of the interval";
      parameter DynaCert.Types.Signal signal = DynaCert.Types.Signal.Nominal "Test signal used when simulated";
      parameter Real freqHz = 1 "Frequency of the Sine and Square test signals [Hz]";
      parameter Real startTime = 0 "Time of the Step test signal [s]";
      parameter DynaCert.Types.Distribution distribution = DynaCert.Types.Distribution.Uniform "Monte Carlo sampling law";
      DynaCert.Interfaces.RealOutput y "The assumed signal (connect it to a plant input)"
        annotation(__Dynacert(kind = "Assume.VaryingInterval", version = "0.1.0"));
    protected
      final parameter Real mid = (min + max) / 2;
      final parameter Real half = (max - min) / 2;
    equation
      y = if signal == DynaCert.Types.Signal.Step then (if time >= startTime then max else mid)
        elseif signal == DynaCert.Types.Signal.Sine then mid + half * sin(2 * DynaCert.Types.pi * freqHz * time)
        elseif signal == DynaCert.Types.Signal.Square then (if sin(2 * DynaCert.Types.pi * freqHz * time) >= 0 then max else min)
        else mid;
      annotation(__Dynacert(kind = "Assume.VaryingInterval", version = "0.1.0"));
    end VaryingInterval;

    block Box "x(0) in the box, per component"
      parameter Real min[:] "Lower corner";
      parameter Real max[size(min, 1)] "Upper corner";
      parameter Real nominal[size(min, 1)] = (min + max) / 2 "Nominal initial value";
      parameter DynaCert.Types.Value at = DynaCert.Types.Value.Nominal "Corner used when simulated";
      parameter DynaCert.Types.Distribution distribution = DynaCert.Types.Distribution.Uniform "Monte Carlo sampling law";
      final parameter Real value[size(min, 1)] = {if at == DynaCert.Types.Value.Min then min[i] elseif at == DynaCert.Types.Value.Max then max[i] else nominal[i] for i in 1:size(min, 1)} "The assumed initial value (bind start values to it)"
        annotation(__Dynacert(kind = "Assume.Box", version = "0.1.0"));
      annotation(__Dynacert(kind = "Assume.Box", version = "0.1.0"));
    end Box;

    block PeakBounded "|d(t)| <= bound for all t (any measurable signal)"
      parameter Real bound(min = 0) "Peak bound; use an array of blocks, d[n](bound = {...}), for one bound per component";
      parameter DynaCert.Types.Signal signal = DynaCert.Types.Signal.Nominal "Test signal used when simulated";
      parameter Real freqHz = 1 "Frequency of the Sine and Square test signals [Hz]";
      parameter Real startTime = 0 "Time of the Step test signal [s]";
      parameter DynaCert.Types.Distribution distribution = DynaCert.Types.Distribution.Uniform "Monte Carlo sampling law";
      DynaCert.Interfaces.RealOutput y "The assumed disturbance (connect it to a plant input)"
        annotation(__Dynacert(kind = "Assume.PeakBounded", version = "0.1.0"));
    equation
      y = if signal == DynaCert.Types.Signal.Step then (if time >= startTime then bound else 0)
        elseif signal == DynaCert.Types.Signal.Sine then bound * sin(2 * DynaCert.Types.pi * freqHz * time)
        elseif signal == DynaCert.Types.Signal.Square then (if sin(2 * DynaCert.Types.pi * freqHz * time) >= 0 then bound else -bound)
        else 0;
      annotation(__Dynacert(kind = "Assume.PeakBounded", version = "0.1.0"));
    end PeakBounded;

    block BallBounded "||d(t)||_2 <= radius for all t (any measurable signal)"
      parameter Integer n = 1 "Dimension";
      parameter Real radius(min = 0) "Radius of the ball";
      parameter DynaCert.Types.Signal signal = DynaCert.Types.Signal.Nominal "Test signal used when simulated";
      parameter Real freqHz = 1 "Frequency of the Sine and Square test signals [Hz]";
      parameter Real startTime = 0 "Time of the Step test signal [s]";
      parameter DynaCert.Types.Distribution distribution = DynaCert.Types.Distribution.Uniform "Monte Carlo sampling law";
      DynaCert.Interfaces.RealOutput y[n] "The assumed disturbance (connect it to a plant input)"
        annotation(__Dynacert(kind = "Assume.BallBounded", version = "0.1.0"));
    protected
      final parameter Real a = radius / sqrt(n) "Per-component amplitude: keeps ||y|| <= radius";
    equation
      for i in 1:n loop
        y[i] = if signal == DynaCert.Types.Signal.Step then (if time >= startTime then a else 0)
          elseif signal == DynaCert.Types.Signal.Sine then a * sin(2 * DynaCert.Types.pi * (freqHz * time + (i - 1) / n))
          elseif signal == DynaCert.Types.Signal.Square then (if sin(2 * DynaCert.Types.pi * (freqHz * time + (i - 1) / n)) >= 0 then a else -a)
          else 0;
      end for;
      annotation(__Dynacert(kind = "Assume.BallBounded", version = "0.1.0"));
    end BallBounded;

    block Reference "r continuous, each derivative given by the next output, r(0) = start"
      parameter Integer order = 2 "Number of derivatives: outputs r, r', ..., r^(order)";
      parameter Real start = 0 "r(0)";
      parameter Real derStart[order - 1] = zeros(order - 1) "r'(0), ..., r^(order-1)(0); the last output is free";
      parameter DynaCert.Types.Signal signal = DynaCert.Types.Signal.Nominal "Test signal of the last output r^(order) when simulated";
      parameter Real amplitude = 1 "Amplitude of the test signal of r^(order)";
      parameter Real freqHz = 0.1 "Frequency of the Sine and Square test signals [Hz]";
      parameter Real startTime = 0 "Time of the Step test signal [s]";
      DynaCert.Interfaces.RealOutput y[order + 1] "r, r', ..., r^(order) (bind or connect them to plant inputs)"
        annotation(__Dynacert(kind = "Assume.Reference", version = "0.1.0"));
    protected
      Real r[order](start = cat(1, {start}, derStart), each fixed = true) "Integrator chain";
    equation
      for k in 1:order - 1 loop
        der(r[k]) = r[k + 1];
      end for;
      der(r[order]) = y[order + 1];
      for k in 1:order loop
        y[k] = r[k];
      end for;
      y[order + 1] = if signal == DynaCert.Types.Signal.Step then (if time >= startTime then amplitude else 0)
        elseif signal == DynaCert.Types.Signal.Sine then amplitude * sin(2 * DynaCert.Types.pi * freqHz * time)
        elseif signal == DynaCert.Types.Signal.Square then (if sin(2 * DynaCert.Types.pi * freqHz * time) >= 0 then amplitude else -amplitude)
        else 0;
      annotation(__Dynacert(kind = "Assume.Reference", version = "0.1.0"));
    end Reference;

    block ReferenceEnvelope "Each derivative of r stays within its bound: |r^(k)(t)| <= bounds[k+1]"
      parameter Real bounds[:] "Bounds on r, r', ..., one per connected output of the Reference";
      DynaCert.Interfaces.RealInput u[size(bounds, 1)] "Connect to the Reference outputs: connect(ref.y, env.u)"
        annotation(__Dynacert(kind = "Assume.ReferenceEnvelope", version = "0.1.0"));
      output Real margin[size(bounds, 1)] "Simulation aid: >= 0 while the envelope holds";
    equation
      for k in 1:size(bounds, 1) loop
        margin[k] = bounds[k] - abs(u[k]);
      end for;
      annotation(__Dynacert(kind = "Assume.ReferenceEnvelope", version = "0.1.0"));
    end ReferenceEnvelope;

    annotation(Documentation(info = "<html><p>Each block has one fixed meaning in the claim (docs/spec-library.md). Uncertainty enters only where the plant exposes it: an input, a parameter, or a start value.</p></html>"));
  end Assume;

  package Guarantee "Guarantees: what must be proved, each with a requirement ID"

    block Bound "|u(t)| <= limit on [0, T)"
      parameter Real limit(min = 0) "Bound on |u|";
      parameter String id "Requirement ID";
      DynaCert.Interfaces.RealInput u "The guaranteed quantity: write e.u = <expression>, or connect it"
        annotation(__Dynacert(kind = "Guarantee.Bound", version = "0.1.0"));
      output Real margin "Simulation aid: >= 0 while the guarantee holds";
    equation
      margin = limit - abs(u);
      annotation(__Dynacert(kind = "Guarantee.Bound", version = "0.1.0"));
    end Bound;

    block Upper "u(t) <= limit on [0, T)"
      parameter Real limit "Upper limit of u";
      parameter String id "Requirement ID";
      DynaCert.Interfaces.RealInput u "The guaranteed quantity: write e.u = <expression>, or connect it"
        annotation(__Dynacert(kind = "Guarantee.Upper", version = "0.1.0"));
      output Real margin "Simulation aid: >= 0 while the guarantee holds";
    equation
      margin = limit - u;
      annotation(__Dynacert(kind = "Guarantee.Upper", version = "0.1.0"));
    end Upper;

    block Lower "u(t) >= limit on [0, T)"
      parameter Real limit "Lower limit of u";
      parameter String id "Requirement ID";
      DynaCert.Interfaces.RealInput u "The guaranteed quantity: write e.u = <expression>, or connect it"
        annotation(__Dynacert(kind = "Guarantee.Lower", version = "0.1.0"));
      output Real margin "Simulation aid: >= 0 while the guarantee holds";
    equation
      margin = u - limit;
      annotation(__Dynacert(kind = "Guarantee.Lower", version = "0.1.0"));
    end Lower;

    annotation(Documentation(info = "<html><p>Each guarantee bounds its input u on [0, T) (states: on [0, T]), for every behaviour the assumptions admit.</p></html>"));
  end Guarantee;

  package Examples "One test model per block: simulates each block with its test signals"
    model IntervalTest
      DynaCert.Assume.Interval nom(min = 0.1, max = 0.3);
      DynaCert.Assume.Interval lo(min = 0.1, max = 0.3, at = DynaCert.Types.Value.Min);
      DynaCert.Assume.Interval hi(min = 0.1, max = 0.3, nominal = 0.25, at = DynaCert.Types.Value.Max);
      Real x(start = 1, fixed = true);
    equation
      der(x) = -(nom.value + lo.value + hi.value) * x;
      annotation(experiment(StopTime = 1));
    end IntervalTest;

    model VaryingIntervalTest
      DynaCert.Assume.VaryingInterval nom(min = -1, max = 2);
      DynaCert.Assume.VaryingInterval step(min = -1, max = 2, signal = DynaCert.Types.Signal.Step, startTime = 0.5);
      DynaCert.Assume.VaryingInterval sine(min = -1, max = 2, signal = DynaCert.Types.Signal.Sine);
      DynaCert.Assume.VaryingInterval square(min = -1, max = 2, signal = DynaCert.Types.Signal.Square);
      Real x(start = 0, fixed = true);
    equation
      der(x) = nom.y + step.y + sine.y + square.y - x;
      annotation(experiment(StopTime = 2));
    end VaryingIntervalTest;

    model BoxTest
      DynaCert.Assume.Box nom(min = {-1, -2}, max = {1, 2});
      DynaCert.Assume.Box lo(min = {-1, -2}, max = {1, 2}, at = DynaCert.Types.Value.Min);
      DynaCert.Assume.Box hi(nominal = {0.5, 0}, min = {-1, -2}, max = {1, 2}, at = DynaCert.Types.Value.Max);
      Real x[2](start = nom.value, each fixed = true);
      Real y[2](start = lo.value, each fixed = true);
      Real z[2](start = hi.value, each fixed = true);
    equation
      der(x) = -x;
      der(y) = -y;
      der(z) = -z;
      annotation(experiment(StopTime = 1));
    end BoxTest;

    model PeakBoundedTest
      DynaCert.Assume.PeakBounded nom(bound = 0.5);
      DynaCert.Assume.PeakBounded step(bound = 0.5, signal = DynaCert.Types.Signal.Step, startTime = 0.5);
      DynaCert.Assume.PeakBounded sine(bound = 0.5, signal = DynaCert.Types.Signal.Sine);
      DynaCert.Assume.PeakBounded square(bound = 0.5, signal = DynaCert.Types.Signal.Square);
      DynaCert.Assume.PeakBounded w[2](bound = {0.1, 0.2}, each signal = DynaCert.Types.Signal.Sine);
      Real x(start = 0, fixed = true);
    equation
      der(x) = nom.y + step.y + sine.y + square.y + w[1].y + w[2].y - x;
      annotation(experiment(StopTime = 2));
    end PeakBoundedTest;

    model BallBoundedTest
      DynaCert.Assume.BallBounded nom(n = 2, radius = 1);
      DynaCert.Assume.BallBounded step(n = 2, radius = 1, signal = DynaCert.Types.Signal.Step, startTime = 0.5);
      DynaCert.Assume.BallBounded sine(n = 3, radius = 1, signal = DynaCert.Types.Signal.Sine);
      DynaCert.Assume.BallBounded square(n = 1, radius = 1, signal = DynaCert.Types.Signal.Square);
      Real x(start = 0, fixed = true);
    equation
      der(x) = sum(nom.y) + sum(step.y) + sum(sine.y) + square.y[1] - x;
      annotation(experiment(StopTime = 2));
    end BallBoundedTest;

    model ReferenceTest
      DynaCert.Assume.Reference nom(order = 2, start = 1);
      DynaCert.Assume.Reference step(order = 1, start = 0, signal = DynaCert.Types.Signal.Step, startTime = 0.5);
      DynaCert.Assume.Reference sine(order = 2, start = 0, derStart = {1}, signal = DynaCert.Types.Signal.Sine, freqHz = 1);
      DynaCert.Assume.Reference square(order = 3, start = 0, signal = DynaCert.Types.Signal.Square, freqHz = 1);
      DynaCert.Assume.ReferenceEnvelope env(bounds = {2, 2, 1});
      Real x(start = 0, fixed = true);
    equation
      connect(sine.y, env.u);
      der(x) = nom.y[1] + step.y[1] + sine.y[1] + square.y[1] - x;
      annotation(experiment(StopTime = 2));
    end ReferenceTest;

    model GuaranteeTest
      DynaCert.Assume.PeakBounded d(bound = 1, signal = DynaCert.Types.Signal.Square);
      Real x(start = 0, fixed = true);
      DynaCert.Guarantee.Bound b(limit = 1.0, id = "T-1");
      DynaCert.Guarantee.Upper up(limit = 1.0, id = "T-2");
      DynaCert.Guarantee.Lower low(limit = -1.0, id = "T-3");
      DynaCert.Horizon horizon(T = 2);
    equation
      der(x) = d.y - x;
      b.u = x;
      up.u = x;
      low.u = x;
      annotation(experiment(StopTime = 2));
    end GuaranteeTest;
  end Examples;

  block Horizon "Finite horizon: the claim holds on [0, T] only (default without this block: every T)"
    parameter Real T(min = 0) "Horizon [s]";
    final parameter Real value = T "The horizon"
      annotation(__Dynacert(kind = "Horizon", version = "0.1.0"));
    annotation(__Dynacert(kind = "Horizon", version = "0.1.0"));
  end Horizon;

  annotation(version = "0.1.0", Documentation(info = "<html>
<p>A DynaCert spec is an ordinary Modelica model that instantiates the plant unmodified,
states assumptions with DynaCert.Assume blocks and guarantees with DynaCert.Guarantee blocks.
Each block class has one fixed meaning in the claim (docs/spec-library.md). When simulated,
each assumption block outputs its nominal value or a test signal chosen by a parameter, so a
spec runs in any Modelica tool. Modelica's own min/max attributes are validity limits and are
never read as assumptions.</p></html>"));
end DynaCert;
