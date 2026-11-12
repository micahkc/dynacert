#!/bin/sh
# rumoca 0.10.3: a qualified library function (Lib.twice) called by a class that lives in a
# --source-root file (user/Plant.mo) is unresolved, unless the main file itself names Lib.
# Expected: both commands write the flat model. The pinned 0.10.1 binary compiles both.
# Seen on: DynaCert 1 QuadrotorFullStack (LieGroups calls) behind any wrapper model.
cd "$(dirname "$0")"
R=${RUMOCA:-$HOME/.cargo/bin/rumoca}
echo "-- main/Top.mo (fails: ER002 unresolved function call 'Lib.twice')"
$R compile main/Top.mo -m Top --source-root user/Plant.mo --source-root Lib --emit flat-mo -o /tmp/repro_top.mo
echo "-- main/TopP.mo (same, plus a direct Lib.twice call in the main file: compiles)"
$R compile main/TopP.mo -m TopP --source-root user/Plant.mo --source-root Lib --emit flat-mo -o /tmp/repro_topp.mo
