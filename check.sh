#!/bin/sh
# Verify the proof modules, then audit the transitive dependencies of the main results.
set -eu
cd "$(dirname "$0")"
lake build
if grep -En '^[[:space:]]*(axiom[[:space:]]|sorry([[:space:]]|$)|admit([[:space:]]|$))|[[:space:]]by[[:space:]]+(sorry|admit)([[:space:]]|$)' QueueHeterogeneity.lean QueueHeterogeneity/*.lean; then
  printf '%s\n' 'Unexpected proof placeholder or custom axiom in project source.' >&2
  exit 1
fi
audit="$(lake env lean Audit.lean)"
printf '%s\n' "$audit"
printf '%s\n' "$audit" | python3 -c '
import re
import sys
s = sys.stdin.read()
seen = re.findall(r"^(.*) depends on axioms:\s*\[([^\]]*)\]", s, re.M)
axiomless = re.findall(r"^.* does not depend on any axioms\s*$", s, re.M)
if len(seen) + len(axiomless) != 15:
    sys.exit("Expected 15 printed declaration audits.")
ok = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in seen:
    actual = {x.strip() for x in raw.split(",") if x.strip()}
    if actual - ok:
        sys.exit(f"{name}: unexpected axioms {sorted(actual-ok)!r}")
print("15 theorem audits passed (standard Lean axioms only).")
'
python3 scripts/check_examples.py
