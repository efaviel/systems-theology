#!/usr/bin/env bash
# Run from any directory on a machine with Python, Lean and Lake installed.
set -euo pipefail

cd "$(dirname "$0")/.."
python_bin="${PYTHON_BIN:-python3}"
"$python_bin" -B tools/research/check_lean_sources.py
cd formal/ddf-lean
lake --no-cache build DDF DDF.AdversarialChecks DDF.FormalTests DDF.Audit ddf_audit ddf_stress ddf_compile
lake --no-cache env .lake/build/bin/ddf_audit
lake --no-cache env .lake/build/bin/ddf_stress
lake --no-cache env .lake/build/bin/ddf_compile --check
"$python_bin" -m json.tool ../../kernel/conclusions.json >/dev/null
