#!/bin/sh
# Run from a checkout or from the extracted release, with elan and Python 3.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 tools/verify.py
python3 tools/connected.py --check
python3 tools/route.py --audit
python3 tools/regression.py
python3 tools/family.py cap 1/2
python3 tools/family.py cap 1/137
python3 tools/family.py bands 1/8 1/4 3/8
python3 tools/family.py bands 1/10000 1/9999 49/100
python3 tools/family.py cube
python3 tools/family.py cube 0 1
python3 tools/family.py cube 1 2/5 0 1
python3 tools/metric.py examples/square.csv
python3 tools/metric.py --align examples/square.csv --check-lean examples/Square.lean
python3 tools/pattern.py --mask examples/heart.txt
python3 tools/islands.py
python3 tools/islands.py 1/4 1/6 1/4 1/20
python3 tools/islands.py 1/100000 33333/100000 1/100000
python3 tools/build_viewer.py --check
python3 tools/path_viewer.py --check
python3 tools/gallery.py --check
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Convex/Measure.olean ]; then
    MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get \
        Mathlib.Analysis.Convex.PathConnected \
        Mathlib.Analysis.Convex.Measure \
        Mathlib.Analysis.Convex.Strict.Extreme \
        Mathlib.Analysis.Convex.Topology \
        Mathlib.Analysis.InnerProductSpace.Convex \
        Mathlib.Analysis.InnerProductSpace.PiL2 \
        Mathlib.Analysis.Normed.Module.Convex \
        Mathlib.Analysis.Normed.Affine.Isometry \
        Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic \
        Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace \
        Mathlib.Tactic.FinCases \
        Mathlib.Tactic.LinearCombination
fi
lake build
python3 tools/audit.py
lake env leanchecker --fresh --verbose Dissections
printf '%s\n' 'All checks passed, including fresh kernel replay.'
