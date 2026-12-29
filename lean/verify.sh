#!/bin/sh
# Run from any directory after installing elan and the pinned dependencies.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lean --version
lake build Paper
mkdir -p .lake
audit=.lake/paper-axioms.log
if ! lake env lean -DwarningAsError=true Check.lean > "$audit" 2>&1; then
  cat "$audit"
  exit 1
fi
cat "$audit"
expected=$(grep -c '^#print axioms ' Check.lean)
awk -v expected="$expected" '
  /depends on axioms/ {
    count++
    if ($0 !~ /depends on axioms: \[propext, Classical.choice, Quot.sound\]$/) bad=1
  }
  /sorryAx|ofReduceBool/ { bad=1 }
  END {
    if (bad || count != expected) {
      print "Axiom audit differs from the pinned build. Inspect the log."
      exit 1
    }
    print "Checked axiom reports for " count " named lemmas and theorems."
  }' "$audit"
lake env leanchecker --verbose Paper
printf '%s\n' 'Build, examples, axiom audit and kernel replay all passed.'
