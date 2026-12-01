#!/usr/bin/env bash
# Run these comparisons from any directory after installing the pinned Lean toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=0
python3 experiments/mathar_exact_cover.py | diff - experiments/mathar_exact_cover.json
python3 experiments/mathar_series.py | diff - experiments/mathar_series.json
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean | diff - ../experiments/mathar_axioms.txt
