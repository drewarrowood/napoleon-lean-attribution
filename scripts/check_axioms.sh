#!/usr/bin/env bash
# Build the project and check that #print axioms reports only standard axioms.
set -euo pipefail
cd "$(dirname "$0")/.."

if ! command -v lake >/dev/null 2>&1; then
  if [[ -x "${HOME}/.elan/bin/lake" ]]; then
    export PATH="${HOME}/.elan/bin:${PATH}"
  fi
fi

# Drop any credential material lake prints when a remote URL is rewritten.
redact() { sed -E 's#x-access-token:[^@]*@#x-access-token:REDACTED@#g'; }

lake build 2>&1 | redact

tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT
lake env lean Napoleon/Axioms.lean 2>&1 | redact >"$tmp"

grep -E "depends on axioms|does not depend on any axioms" "$tmp"

python3 - "$tmp" <<'PY'
import sys
text = open(sys.argv[1], encoding="utf-8").read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
required = [
    "Napoleon.napoleon_of_offset",
    "Napoleon.napoleon_outer",
    "Napoleon.napoleon_inner",
    "Napoleon.rutherford_1825_question_1439",
    "Napoleon.apex_equilateral",
    "Napoleon.centroid_offset_im",
    "Napoleon.left_im_cycle",
    "Napoleon.outer_centroids_lie_outward",
    "Napoleon.inner_centroids_lie_inward",
    "Napoleon.positivelyOriented_vertices_ne",
    "Napoleon.right_isosceles_napoleon_nontrivial",
]
found = []
for raw in text.splitlines():
    line = raw.strip()
    if "depends on axioms" not in line and "does not depend on any axioms" not in line:
        continue
    name = line.split("'", 2)[1]
    found.append(name)
    if "does not depend on any axioms" in line:
        continue
    inside = line.split("[", 1)[1].rsplit("]", 1)[0]
    axioms = [part.strip() for part in inside.split(",") if part.strip()]
    extra = [ax for ax in axioms if ax not in allowed]
    if extra:
        print(f"FAIL: {name} depends on {extra}", file=sys.stderr)
        sys.exit(1)
missing = [name for name in required if name not in found]
if missing:
    print(f"FAIL: missing axiom report for {missing}", file=sys.stderr)
    sys.exit(1)
print(f"PASS ({len(found)} declarations, standard axioms only)")
PY

unfinished=$(printf '%s%s|%s%s' 'sor' 'ry' 'adm' 'it')
if grep -nE "$unfinished" Napoleon.lean Napoleon/*.lean; then
  echo "FAIL: unfinished proof marker in a Lean source" >&2
  exit 1
fi
