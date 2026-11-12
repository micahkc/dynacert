"""The DynaCert 2 library names the converter emits, in one table.

Conforms to `modelica/DynaCert/package.mo` (library version below). If the library renames a
block, parameter or connector, change it here only.
"""

LIBRARY_VERSION = "0.1.0"

# block classes
INTERVAL = "DynaCert.Assume.Interval"
VARYING_INTERVAL = "DynaCert.Assume.VaryingInterval"
BOX = "DynaCert.Assume.Box"
PEAK = "DynaCert.Assume.PeakBounded"
BALL = "DynaCert.Assume.BallBounded"
REFERENCE = "DynaCert.Assume.Reference"
REFERENCE_ENVELOPE = "DynaCert.Assume.ReferenceEnvelope"
BOUND = "DynaCert.Guarantee.Bound"
UPPER = "DynaCert.Guarantee.Upper"
LOWER = "DynaCert.Guarantee.Lower"
HORIZON = "DynaCert.Horizon"

# parameters and connectors
P_MIN, P_MAX, P_NOMINAL = "min", "max", "nominal"
O_VALUE = "value"            # Interval.value (scalar), Box.value[n]: parameters
P_BOUND = "bound"            # PeakBounded: scalar; arrays of blocks carry one per component
O_Y = "y"                    # PeakBounded.y (scalar), BallBounded.y[n], Reference.y[order+1]
P_N = "n"                    # BallBounded dimension
P_RADIUS = "radius"
P_ORDER = "order"
P_START = "start"            # Reference: r(0)
P_DER_START = "derStart"     # Reference: r'(0) .. r^(order-1)(0); r^(order) is free
P_BOUNDS = "bounds"          # ReferenceEnvelope: one per derivative
I_ENV_U = "u"                # ReferenceEnvelope input
P_LIMIT, P_ID = "limit", "id"
I_U = "u"                    # Guarantee input
P_T = "T"                    # Horizon.T

# instance names in the generated specs
PLANT = "plant"
INITIAL_BOX = "x0"
HORIZON_INSTANCE = "horizon"
REFERENCE_INSTANCE = "ref"   # when the model has one reference chain
