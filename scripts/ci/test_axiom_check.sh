#!/usr/bin/env bash
# Self-test of the axiom audit: plant public and private violations in the current file and in
# compiled imported project modules (both regular and Lean 4 `module`-system files), plus clean
# public/private proofs and an outside-project module in the `DFT` namespace. Verify the audit
# flags the exact expected declaration names and non-standard axiom lists, rejects the run with
# a non-zero exit status, and passes a clean-only check (including the three standard axioms).
set -euo pipefail
cd "$(dirname "$0")/../.."
tc_dir=$(sed 's|leanprover/lean4:|leanprover--lean4---|' lean-toolchain)
export PATH="${ELAN_HOME:-$HOME/.elan}/toolchains/$tc_dir/bin:$PATH"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

mkdir -p "$tmp/ForMathlib" "$tmp/QM" "$tmp/DFT" "$tmp/ExternalSelfTest"

cat > "$tmp/ForMathlib/AxiomCheckSelfTest.lean" <<'LEAN'
private axiom importedPrivateAxiom_selfTest : False
private theorem importedPrivateUses_selfTest : False := importedPrivateAxiom_selfTest
private theorem importedPrivateClean_selfTest (P : Prop) : P ∨ ¬ P := Classical.em P

namespace ForeignSelfTestNS
private axiom importedPrivateOtherNS_selfTest : False
end ForeignSelfTestNS
LEAN

cat > "$tmp/QM/AxiomCheckSelfTestMod.lean" <<'LEAN'
module

public theorem importedModPublicClean_selfTest : True := trivial
private axiom importedModPrivateAxiom_selfTest : False
private theorem importedModPrivateUses_selfTest : False := importedModPrivateAxiom_selfTest
private theorem importedModPrivateClean_selfTest : (2 : Nat) + 2 = 4 := rfl
theorem importedModImplicitPrivateUses_selfTest : False := importedModPrivateAxiom_selfTest
LEAN

cat > "$tmp/ExternalSelfTest/Outside.lean" <<'LEAN'
axiom DFT.outsidePublicAxiom_selfTest : False
private axiom DFT.outsidePrivateAxiom_selfTest : False
LEAN

cat > "$tmp/DFT/AxiomCheckSelfTestClean.lean" <<'LEAN'
theorem importedCleanPublic_selfTest : (1 : Nat) + 1 = 2 := rfl
private theorem importedCleanPrivate_selfTest (P : Prop) : P ∨ ¬ P := Classical.em P
LEAN

LEAN_PATH="$tmp:$(lean --print-libdir)" lean \
  -o "$tmp/ForMathlib/AxiomCheckSelfTest.olean" "$tmp/ForMathlib/AxiomCheckSelfTest.lean" --root="$tmp"
LEAN_PATH="$tmp:$(lean --print-libdir)" lean \
  -o "$tmp/QM/AxiomCheckSelfTestMod.olean" "$tmp/QM/AxiomCheckSelfTestMod.lean" --root="$tmp"
LEAN_PATH="$tmp:$(lean --print-libdir)" lean \
  -o "$tmp/ExternalSelfTest/Outside.olean" "$tmp/ExternalSelfTest/Outside.lean" --root="$tmp"
LEAN_PATH="$tmp:$(lean --print-libdir)" lean \
  -o "$tmp/DFT/AxiomCheckSelfTestClean.olean" "$tmp/DFT/AxiomCheckSelfTestClean.lean" --root="$tmp"

python3 - "$tmp" <<'PY'
from pathlib import Path
import sys

tmp = Path(sys.argv[1])
src = Path('scripts/ci/AxiomCheck.lean').read_text(encoding='utf-8')
anchor = 'open Lean Elab Command'
if anchor not in src:
    raise SystemExit(f'missing anchor {anchor!r} in scripts/ci/AxiomCheck.lean')

extra_imports = (
    'import ForMathlib.AxiomCheckSelfTest\n'
    'import QM.AxiomCheckSelfTestMod\n'
    'import DFT.AxiomCheckSelfTestClean\n'
    'import ExternalSelfTest.Outside\n'
)
planted = '''
axiom DFT.fakeAxiom : 1 = 2
theorem DFT.usesFake : 1 = 2 := DFT.fakeAxiom
theorem Matrix.usesSorry_selfTest : (2 : Nat) + 2 = 5 := by sorry
theorem DFT.clean_selfTest : (2 : Nat) + 2 = 4 := rfl
private axiom privateAxiom_selfTest : False
private theorem privateUses_selfTest : False := privateAxiom_selfTest
private theorem privateSorry_selfTest : False := by sorry
private theorem privateClean_selfTest : (2 : Nat) + 2 = 4 := rfl
private theorem privateCleanStd_selfTest (P : Prop) : P ∨ ¬ P := Classical.em P
private axiom «_privateUnderscoreAxiom_selfTest» : False
private theorem «_privateUnderscoreUses_selfTest» : False := «_privateUnderscoreAxiom_selfTest»
'''
(tmp / 'SelfTest.lean').write_text(
    extra_imports + src.replace(anchor, planted + '\n' + anchor, 1),
    encoding='utf-8',
)

audit_body = src[src.index(anchor):]
clean_src = (
    'import Lean\n'
    'import DFT.AxiomCheckSelfTestClean\n'
    'import ExternalSelfTest.Outside\n\n'
    'theorem cleanPublic_selfTest : True := trivial\n'
    'private theorem cleanPrivate_selfTest (P : Prop) : P ∨ ¬ P := Classical.em P\n\n'
    + audit_body
)
(tmp / 'CleanSelfTest.lean').write_text(clean_src, encoding='utf-8')
PY

# 1. Clean-only check (outside module in DFT namespace must be ignored; private/public clean proofs pass).
set +e
LEAN_PATH="$tmp:$(lean --print-libdir)" lean "$tmp/CleanSelfTest.lean" --root="$tmp" >"$tmp/clean.out" 2>&1
clean_rc=$?
set -e

# 2. Full audit self-test spliced into scripts/ci/AxiomCheck.lean (with ForMathlib, QM, DFT imported).
# Lean's `findOLean` resolves each root module name (`ForMathlib`, `QM`, `DFT`) to the first matching
# entry in `LEAN_PATH` and caches it, so expose built artifacts alongside the temporary fixtures via a
# shallow symlink overlay inside `$tmp` without modifying `.lake/build`.
build_lib="$PWD/.lake/build/lib/lean"
for lib in ForMathlib QM DFT; do
  for entry in "$build_lib/$lib".*; do
    if [ -e "$entry" ]; then
      ln -s "$entry" "$tmp/"
    fi
  done
  if [ -d "$build_lib/$lib" ]; then
    for entry in "$build_lib/$lib"/*; do
      if [ -e "$entry" ]; then
        ln -s "$entry" "$tmp/$lib/"
      fi
    done
  fi
done
base_lean_path=$(lake env printenv LEAN_PATH)
set +e
LEAN_PATH="$tmp:$base_lean_path" lean "$tmp/SelfTest.lean" --root="$tmp" >"$tmp/selftest.out" 2>&1
rc=$?
set -e

python3 - "$rc" "$clean_rc" "$tmp/selftest.out" "$tmp/clean.out" <<'PY'
from pathlib import Path
import re
import sys

rc = int(sys.argv[1])
clean_rc = int(sys.argv[2])
out = Path(sys.argv[3]).read_text(encoding='utf-8')
clean_out = Path(sys.argv[4]).read_text(encoding='utf-8')

ok_re = re.compile(r'axiom check OK: (\d+) declarations use only standard axioms')
clean_match = ok_re.search(clean_out)
if clean_rc != 0 or not clean_match or int(clean_match.group(1)) < 4:
    print('axiom audit self-test FAILED (clean check did not pass)')
    print(f'exit={clean_rc}')
    print(clean_out)
    sys.exit(1)

flagged_re = re.compile(r'error: (.+?) uses non-standard axioms \[(.*)\]\s*$')
flagged = {}
duplicates = []
other_errors = []
for line in out.splitlines():
    m = flagged_re.search(line)
    if m:
        name = m.group(1)
        raw = m.group(2).strip()
        axs = tuple(a.strip() for a in raw.split(',') if a.strip()) if raw else ()
        if name in flagged:
            duplicates.append(name)
        flagged[name] = axs
    elif ': error:' in line or line.startswith('error:'):
        other_errors.append(line)

expected = {
    'DFT.fakeAxiom': ('DFT.fakeAxiom',),
    'DFT.usesFake': ('DFT.fakeAxiom',),
    'Matrix.usesSorry_selfTest': ('sorryAx',),
    '_private.SelfTest.0.privateAxiom_selfTest': ('_private.SelfTest.0.privateAxiom_selfTest',),
    '_private.SelfTest.0.privateUses_selfTest': ('_private.SelfTest.0.privateAxiom_selfTest',),
    '_private.SelfTest.0.privateSorry_selfTest': ('sorryAx',),
    '_private.SelfTest.0._privateUnderscoreAxiom_selfTest': (
        '_private.SelfTest.0._privateUnderscoreAxiom_selfTest',
    ),
    '_private.SelfTest.0._privateUnderscoreUses_selfTest': (
        '_private.SelfTest.0._privateUnderscoreAxiom_selfTest',
    ),
    '_private.ForMathlib.AxiomCheckSelfTest.0.importedPrivateAxiom_selfTest': (
        '_private.ForMathlib.AxiomCheckSelfTest.0.importedPrivateAxiom_selfTest',
    ),
    '_private.ForMathlib.AxiomCheckSelfTest.0.importedPrivateUses_selfTest': (
        '_private.ForMathlib.AxiomCheckSelfTest.0.importedPrivateAxiom_selfTest',
    ),
    '_private.ForMathlib.AxiomCheckSelfTest.0.ForeignSelfTestNS.importedPrivateOtherNS_selfTest': (
        '_private.ForMathlib.AxiomCheckSelfTest.0.ForeignSelfTestNS.importedPrivateOtherNS_selfTest',
    ),
    '_private.QM.AxiomCheckSelfTestMod.0.importedModPrivateAxiom_selfTest': (
        '_private.QM.AxiomCheckSelfTestMod.0.importedModPrivateAxiom_selfTest',
    ),
    '_private.QM.AxiomCheckSelfTestMod.0.importedModPrivateUses_selfTest': (
        '_private.QM.AxiomCheckSelfTestMod.0.importedModPrivateAxiom_selfTest',
    ),
    '_private.QM.AxiomCheckSelfTestMod.0.importedModImplicitPrivateUses_selfTest': (
        '_private.QM.AxiomCheckSelfTestMod.0.importedModPrivateAxiom_selfTest',
    ),
}

missing = sorted(set(expected) - set(flagged))
unexpected = sorted(set(flagged) - set(expected))
wrong_axioms = {k: (flagged[k], expected[k]) for k in sorted(set(expected) & set(flagged)) if flagged[k] != expected[k]}

if rc == 0 or ok_re.search(out) or other_errors or duplicates or missing or unexpected or wrong_axioms:
    print('axiom audit self-test FAILED')
    print(f'exit={rc}')
    if missing:
        print('missing flagged declarations:', missing)
    if unexpected:
        print('unexpected flagged declarations:', unexpected)
    if wrong_axioms:
        print('wrong axioms reported:', wrong_axioms)
    if duplicates:
        print('duplicate flagged declarations:', duplicates)
    if other_errors:
        print('other Lean errors:', other_errors)
    print(out)
    sys.exit(1)

print(
    f'axiom audit self-test OK '
    f'(flagged exact {len(flagged)} planted violations; clean check verified {clean_match.group(1)} declarations)'
)
PY
