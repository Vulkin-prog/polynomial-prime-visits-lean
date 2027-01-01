#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/check_surface.py
lake build VisitsSolution VisitsChallenge
lake env lean -DautoImplicit=false scripts/PrimeCarrier.lean
lake env lean --run scripts/Constants.lean
check_axioms() {
  lake env lean "$1" | awk -v expected="$(grep -c '^#print axioms ' "$1")" '
  {print}
  /does not depend on any axioms/ {count++}
  /depends on axioms: / {
    count++
    if ($0 !~ /depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\]$/)
      bad++
  }
  END {
    if (expected == 0 || count != expected || bad > 0) {
      print "Missing declarations or unexpected axioms" > "/dev/stderr"
      exit 1
    }
    print count " declarations audited"
  }'
}
check_axioms scripts/Audit.lean
check_axioms scripts/Intermediate.lean
lake env lean --run scripts/DependencyAudit.lean
