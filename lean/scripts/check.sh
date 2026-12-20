#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

for file in lean-toolchain lakefile.toml lake-manifest.json Kusner7D.lean RegistryChallenge.lean RegistrySolution.lean comparator.json CLAIM_MAP.tsv PrintAxioms.lean FROZEN_STATEMENTS_SHA256SUMS; do
    if [[ ! -s "$file" ]]; then
        echo "Missing or empty release input: $file" >&2
        exit 1
    fi
done

sha256sum -c FROZEN_STATEMENTS_SHA256SUMS

set +e
rg -n -w 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|csimp|debug\.skipKernelTC' Kusner7D.lean Kusner7D RegistrySolution.lean PrintAxioms.lean
rg_rc=$?
set -e
if [[ "$rg_rc" -ne 1 ]]; then
    echo "Banned-word scan failed on proof files (rc=$rg_rc)." >&2
    exit 1
fi

set +e
rg -n -w 'admit|native_decide|axiom|unsafe|implemented_by|extern|csimp|debug\.skipKernelTC' RegistryChallenge.lean
rg_ch_rc=$?
set -e
if [[ "$rg_ch_rc" -ne 1 ]]; then
    echo "Banned-word scan failed on RegistryChallenge.lean (rc=$rg_ch_rc)." >&2
    exit 1
fi

test "$(rg -c '^  sorry$' RegistryChallenge.lean)" = 1
test "$(rg -cw 'sorry' RegistryChallenge.lean)" = 1

if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
        echo 'The linked package cache is missing Mathlib.olean.' >&2
        exit 1
    fi
    lake exe cache get
fi

lake env lean --version
lake --no-cache build Kusner7D RegistrySolution RegistryChallenge
report=$(lake env lean PrintAxioms.lean)
printf '%s\n' "$report"
python3 - "$report" <<'PY'
import json
import pathlib
import re
import sys

expected = re.findall(r"^#print axioms (\S+)$", pathlib.Path("PrintAxioms.lean").read_text(), re.M)
targets = set(json.loads(pathlib.Path("comparator.json").read_text())["theorem_names"])
reported = {}
for name, used in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", sys.argv[1]):
    reported[name] = {word.strip() for word in used.split(",") if word.strip()}
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(expected) != len(set(expected)) or not targets <= set(expected) or set(reported) != set(expected):
    sys.exit("Missing, duplicate, or unexpected declaration in the axiom report.")
if any(deps - allowed for deps in reported.values()):
    sys.exit("A declaration depends on an unpermitted axiom.")
print(f"Verified {len(reported)} named axiom reports, including all {len(targets)} compared declaration(s).")
PY
