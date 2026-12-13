#!/usr/bin/env bash
# The gate: builds every target, collects every `#print axioms` line, and runs the closure,
# import-closure and statement checks. Run from the repository root:
#
#   scripts/gate.sh [OUTPUT_DIR]        # default OUTPUT_DIR: gate-out
#
# Environment: LAKE (default `lake`) — the Lake command, e.g. LAKE="taskset -c 0-7 lake".
# Writes one log per check into OUTPUT_DIR and a summary `result`: its first line is the commit,
# then one `PASS <check>` or `FAIL <check>` line per check, with the measured closure counts.
# Exit status 0 iff there is no FAIL line.
cd "$(dirname "$0")/.." || exit 1
D="${1:-gate-out}"; mkdir -p "$D"; D="$(cd "$D" && pwd)"
L="${LAKE:-lake}"
R=$D/result; : > $R; ok(){ echo "PASS $1" >> $R; }; bad(){ echo "FAIL $1" >> $R; }
echo "HEAD $(git rev-parse HEAD)" >> $R
$L build Lib Shared Center Center.Proof.AxiomAudit W4W1 > $D/build.log 2>&1 && ok build || bad build
$L build Solution S6Shortcuts S6 Challenge NativeSolution OldSolution Hopf.Proof.Final > $D/chain.log 2>&1 && ok chain || bad chain
$L build Lib.AxiomAudit Shared.Proof.AxiomAudit W4W1.AxiomAudit Unused > $D/audit.log 2>&1 && ok audits || bad audits
if cat $D/build.log $D/audit.log $D/chain.log | awk '{ if (pend) { line = line " " $0 } else { line = $0 }; if (line ~ /,[ \t]*$/) { pend = 1 } else { pend = 0; print line; line = "" } }' | grep "depends on axioms" | sed 's/  */ /g' | grep -v '\[propext, Classical.choice, Quot.sound\]' | grep -v 'axioms: \[\]' | grep -v 'axioms: \[propext\]' | grep -v 'axioms: \[propext, Quot.sound\]' | grep -v 'axioms: \[propext, Classical.choice\]' | grep -v 'axioms: \[Quot.sound\]' | grep -q .; then bad probes; else ok probes; fi
grep -q sorryAx $D/build.log $D/audit.log $D/chain.log && bad sorryAx || ok "no sorryAx"
python3 scripts/lib_stock_census.py --check 2>&1 | tail -1 | grep -q PASS && ok census || bad census
{ grep -rln '^import \(Shared\|Hopf\|Center\|W4W1\)' Lib --include=*.lean; grep -rln '^import \(Hopf\|Center\)' Shared --include=*.lean; grep -rln '^import Hopf' Center --include=*.lean; grep -rln '^import Center' Hopf S6 --include=*.lean 2>/dev/null; grep -ln '^import \(Hopf\|Shared.Proof.LCP\|Unused\|W4W1.Legacy\)' NativeSolution.lean W4W1/NativeEndpoint.lean W4W1/NativeHomologyEndpoint.lean 2>/dev/null; } | grep -q . && bad isolation || ok isolation
$L env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf > $D/closure.log 2>&1 && ok closure || bad closure
tail -2 $D/closure.log >> $R
$L env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native_realization Hopf > $D/closure2.log 2>&1 && ok closure-realization || bad closure-realization
head -1 $D/closure2.log >> $R
for P in Hopf Hopf.Proof Shared.Proof.LCP Unused W4W1.Legacy W4W1.CenterNativeComplexAtlas; do
  $L env lean --run scripts/closure_count.lean W4W1.NativeEndpoint Center.Native.mathoverflow_1973_native $P > $D/closure-native-$P.log 2>&1 && ok "closure-native-$P" || bad "closure-native-$P"
  head -1 $D/closure-native-$P.log >> $R
  grep -q ', 0 from modules with prefix' $D/closure-native-$P.log || bad "closure-native-$P-nonzero"
done
for P in Hopf Hopf.Proof Shared.Proof.LCP Unused W4W1.Legacy W4W1.CenterNativeComplexAtlas; do
  $L env lean --run scripts/closure_count.lean Solution Mathoverflow1973.mathoverflow_1973 $P > $D/closure-solution-$P.log 2>&1 && ok "closure-solution-$P" || bad "closure-solution-$P"
  head -1 $D/closure-solution-$P.log >> $R
  grep -q ', 0 from modules with prefix' $D/closure-solution-$P.log || bad "closure-solution-$P-nonzero"
done
for M in W4W1.NativeEndpoint NativeSolution Solution; do for X in Placeholders PlaceholdersClosed; do
  $L env lean --run scripts/import_closure_check.lean $M Center.Native.$X > $D/import-$M-$X.log 2>&1 && ok "import-closure-$M-no-$X" || bad "import-closure-$M-no-$X"
done; done
$L env lean --run scripts/import_closure_check.lean W4W1.NativeCircuit Center.Native.Placeholders > $D/import-control.log 2>&1; [ $? -eq 1 ] && ok import-closure-control-present || bad import-closure-control-present
$L env lean --run scripts/native_statement_check.lean > $D/statement-check.log 2>&1 && ok native-statement-check || bad native-statement-check
$L env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native_realization Shared.Proof.LCP > $D/closure3.log 2>&1 && ok closure-realization-lcp || bad closure-realization-lcp
head -1 $D/closure3.log >> $R
for P in Center W4W1; do
  $L env lean --run scripts/closure_count.lean OldSolution Mathoverflow1973.mathoverflow_1973 $P > $D/closure-old-$P.log 2>&1 && ok "closure-old-$P" || bad "closure-old-$P"
  head -1 $D/closure-old-$P.log >> $R
  grep -q ', 0 from modules with prefix' $D/closure-old-$P.log || bad "closure-old-$P-nonzero"
done
$L env lean --run scripts/closure_count.lean OldSolution Mathoverflow1973.mathoverflow_1973 Hopf > $D/closure-old-Hopf.log 2>&1; head -1 $D/closure-old-Hopf.log >> $R
grep -q ', 0 from modules with prefix' $D/closure-old-Hopf.log && bad old-proof-not-old || ok old-proof-uses-Hopf
[ "$(git grep -n '^import \(Hopf.Proof.Final\|NativeSolution\)$' -- '*.lean' | sort | tr '\n' ' ')" = "OldSolution.lean:6:import Hopf.Proof.Final Solution.lean:66:import NativeSolution " ] && ok two-root-imports || bad two-root-imports
cat $R
! grep -q '^FAIL' $R
