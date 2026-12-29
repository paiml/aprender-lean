#!/usr/bin/env bash
# Zero-dependency PV-LEAN-004 contract-to-theorem pairing verifier.
# Checks every contracts/pv/*.contract.yaml has a contract_id and every
# lean_theorem entry resolves to core/Axioms.lean or math/Axioms.lean.
set -euo pipefail

die() { printf 'verify_contracts: error: %s\n' "$*" >&2; exit 1; }

_SELF_TEST_TMP=""
cleanup() {
  local stmp="${_SELF_TEST_TMP:-}"
  _SELF_TEST_TMP=""
  if [[ -n "$stmp" && "$stmp" != "/" ]]; then rm -rf -- "${stmp:?}"; fi
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

verify_contracts() {
  local root="$1"
  local cdir="$root/contracts/pv"
  local ax_core="$root/core/Axioms.lean"
  local ax_math="$root/math/Axioms.lean"
  if [[ ! -d "$cdir" ]]; then die "missing contracts directory: $cdir"; fi
  if [[ ! -f "$ax_core" || ! -f "$ax_math" ]]; then die "missing Axioms.lean files"; fi

  local f cid thm files=0 thms=0 file_thms
  while IFS= read -r f; do
    files=$((files + 1))
    cid="$(awk -F':[[:space:]]*' '/^contract_id:/{gsub(/["'\'']/, "", $2); print $2; exit}' "$f")"
    if [[ -z "$cid" ]]; then die "missing contract_id in $f"; fi
    file_thms=0
    while IFS= read -r thm; do
      if [[ -z "$thm" ]]; then continue; fi
      file_thms=$((file_thms + 1))
      thms=$((thms + 1))
      if ! awk -v t="$thm" 'NF == 1 && $1 == t {found=1; exit} END {exit !found}' "$ax_core" \
        && ! awk -v t="$thm" 'NF == 1 && $1 == t {found=1; exit} END {exit !found}' "$ax_math"; then
        die "unverified lean_theorem '$thm' in $f (not in core/Axioms.lean or math/Axioms.lean)"
      fi
    done < <(awk -F'lean_theorem:[[:space:]]*' '/lean_theorem:/{gsub(/["'\''[:space:]]/, "", $2); print $2}' "$f")
    if [[ "$file_thms" -eq 0 ]]; then die "anti-vacuity failure: 0 lean_theorem entries in $f"; fi
  done < <(find "$cdir" -maxdepth 1 -type f -name '*.contract.yaml' | sort)

  if [[ "$files" -eq 0 ]]; then die "anti-vacuity failure: 0 contract.yaml files in $cdir"; fi
  if [[ "$thms" -eq 0 ]]; then die "anti-vacuity failure: 0 lean_theorem entries in $cdir"; fi
  printf 'verify_contracts: ok (%d contract files, %d paired theorems)\n' "$files" "$thms"
}

assert_fail() {
  local want="$1" err
  shift
  if err="$("$@" 2>&1 >/dev/null)"; then die "self-test: expected failure ($want) but succeeded"; fi
  if ! grep -qF -- "$want" <<< "$err"; then die "self-test: expected '$want', got: $err"; fi
}

run_self_test() {
  local base work
  _SELF_TEST_TMP="$(mktemp -d)"
  base="$_SELF_TEST_TMP/good"
  mkdir -p "$base/contracts/pv" "$base/core" "$base/math"
  printf '  AprenderLean.Core.ok\n' > "$base/core/Axioms.lean"
  printf '  AprenderLean.Math.ok\n' > "$base/math/Axioms.lean"
  printf 'contract_id: PV-TEST-001\nobligations:\n  - lean_theorem: AprenderLean.Core.ok\n' > "$base/contracts/pv/test.contract.yaml"

  bash "$0" --root "$base" >/dev/null
  work="$_SELF_TEST_TMP/m1"; cp -a "$base" "$work"; rm -f "$work/contracts/pv/test.contract.yaml"
  assert_fail "anti-vacuity failure: 0 contract.yaml" bash "$0" --root "$work"
  work="$_SELF_TEST_TMP/m2"; cp -a "$base" "$work"
  printf '  - lean_theorem: AprenderLean.Core.missing\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"
  work="$_SELF_TEST_TMP/m3"; cp -a "$base" "$work"
  printf 'obligations:\n  - lean_theorem: AprenderLean.Core.ok\n' > "$work/contracts/pv/test.contract.yaml"
  assert_fail "missing contract_id" bash "$0" --root "$work"
  work="$_SELF_TEST_TMP/m4"; cp -a "$base" "$work"
  printf '  AprenderLean.Core.ok_extra\n' > "$work/core/Axioms.lean"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"
  work="$_SELF_TEST_TMP/m5"; cp -a "$base" "$work"
  printf 'contract_id: PV-TEST-EMPTY\nobligations: []\n' > "$work/contracts/pv/empty.contract.yaml"
  assert_fail "anti-vacuity failure: 0 lean_theorem entries in" bash "$0" --root "$work"
  printf 'verify_contracts: self-test ok (6 checks passed)\n'
}

ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
SELF_TEST=0
while [[ "$#" -gt 0 ]]; do
  case "$1" in
    --root) if [[ "$#" -lt 2 ]]; then die "--root requires a value"; fi; ROOT="$2"; shift 2 ;;
    --self-test) SELF_TEST=1; shift ;;
    *) die "unknown argument: $1" ;;
  esac
done
if [[ "$SELF_TEST" -eq 1 ]]; then run_self_test; exit 0; fi
verify_contracts "$ROOT"
