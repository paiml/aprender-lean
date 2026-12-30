#!/usr/bin/env bash
# Zero-dependency PV-LEAN-004 contract-to-theorem pairing verifier.
# Checks every contracts/pv/*.contract.yaml has a non-empty contract_id and
# every lean_theorem entry is non-empty and appears as an exact theorem
# identifier in core/Axioms.lean or math/Axioms.lean.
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

has_exact_theorem() {
  local thm="$1" axioms_file="$2"
  awk -v want="$thm" '
    /^apl_axioms_subset([[:space:]]|$)/ { in_list = 1 }
    in_list {
      line = $0
      sub(/--.*/, "", line)
      n = split(line, toks, /[[:space:]]+/)
      for (i = 1; i <= n; i++) {
        if (toks[i] == want) { found = 1; exit }
      }
    }
    END { exit (found ? 0 : 1) }
  ' "$axioms_file"
}

verify_contracts() {
  local root="$1"
  local cdir="$root/contracts/pv"
  local ax_core="$root/core/Axioms.lean"
  local ax_math="$root/math/Axioms.lean"
  if [[ ! -d "$cdir" ]]; then die "missing contracts directory: $cdir"; fi
  if [[ ! -f "$ax_core" || ! -f "$ax_math" ]]; then die "missing Axioms.lean files"; fi

  local f cid thm files=0 thms=0 file_thms=0
  while IFS= read -r f; do
    files=$((files + 1))
    cid="$(awk '
      /^[[:space:]]*contract_id:[[:space:]]*/ {
        val = $0
        sub(/^[^:]*:[[:space:]]*/, "", val)
        sub(/[[:space:]]*#.*$/, "", val)
        gsub(/["'\'']/, "", val)
        gsub(/^[[:space:]]+|[[:space:]]+$/, "", val)
        print val
        exit
      }
    ' "$f")"
    if [[ -z "$cid" ]]; then die "missing contract_id in $f"; fi

    file_thms=0
    while IFS= read -r thm; do
      if [[ -z "$thm" ]]; then
        die "empty lean_theorem in $f"
      fi
      file_thms=$((file_thms + 1))
      thms=$((thms + 1))
      if ! has_exact_theorem "$thm" "$ax_core" && ! has_exact_theorem "$thm" "$ax_math"; then
        die "unverified lean_theorem '$thm' in $f (not in core/Axioms.lean or math/Axioms.lean)"
      fi
    done < <(awk '
      /^[[:space:]]*(-[[:space:]]*)?lean_theorem:[[:space:]]*/ {
        val = $0
        sub(/^[^:]*:[[:space:]]*/, "", val)
        sub(/[[:space:]]*#.*$/, "", val)
        gsub(/["'\'']/, "", val)
        gsub(/^[[:space:]]+|[[:space:]]+$/, "", val)
        print val
      }
    ' "$f")
    if [[ "$file_thms" -eq 0 ]]; then
      die "anti-vacuity failure: 0 lean_theorem entries in $f"
    fi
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
  if [[ -z "$_SELF_TEST_TMP" || "$_SELF_TEST_TMP" == "/" ]]; then die "mktemp failed"; fi
  base="$_SELF_TEST_TMP/good"
  mkdir -p "$base/contracts/pv" "$base/core" "$base/math"
  printf 'apl_axioms_subset\n  AprenderLean.Core.ok_exact\n' > "$base/core/Axioms.lean"
  printf 'apl_axioms_subset\n  AprenderLean.Math.ok_exact\n' > "$base/math/Axioms.lean"
  printf 'contract_id: PV-TEST-001\nobligations:\n  - id: o1\n    lean_theorem: AprenderLean.Core.ok_exact\n  - id: o2\n    lean_theorem: AprenderLean.Math.ok_exact\n' > "$base/contracts/pv/test.contract.yaml"

  # 1. Valid contract passes
  bash "$0" --root "$base" >/dev/null

  # 2. Missing contracts/pv directory fails
  work="$_SELF_TEST_TMP/m_nodir"
  mkdir -p "$work/core" "$work/math"
  cp -- "$base/core/Axioms.lean" "$work/core/Axioms.lean"
  cp -- "$base/math/Axioms.lean" "$work/math/Axioms.lean"
  assert_fail "missing contracts directory" bash "$0" --root "$work"

  # 3. 0 contract files fails (anti-vacuity)
  work="$_SELF_TEST_TMP/m_zero"; cp -a "$base" "$work"; rm -f -- "$work/contracts/pv/test.contract.yaml"
  assert_fail "anti-vacuity failure: 0 contract.yaml" bash "$0" --root "$work"

  # 4. Missing theorem fails
  work="$_SELF_TEST_TMP/m_missing_thm"; cp -a "$base" "$work"
  printf '  - id: o3\n    lean_theorem: AprenderLean.Core.missing\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"

  # 5. Prefix/substring theorem fails (must be exact identifier)
  work="$_SELF_TEST_TMP/m_prefix"; cp -a "$base" "$work"
  printf '  - id: o4\n    lean_theorem: AprenderLean.Core.ok\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"

  # 6. Empty lean_theorem fails
  work="$_SELF_TEST_TMP/m_empty_thm"; cp -a "$base" "$work"
  printf '  - id: o5\n    lean_theorem:\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "empty lean_theorem" bash "$0" --root "$work"

  # 7. Missing contract_id fails
  work="$_SELF_TEST_TMP/m_nocid"; cp -a "$base" "$work"
  printf 'obligations:\n  - lean_theorem: AprenderLean.Core.ok_exact\n' > "$work/contracts/pv/test.contract.yaml"
  assert_fail "missing contract_id" bash "$0" --root "$work"

  # 8. Contract file with 0 lean_theorem entries fails
  work="$_SELF_TEST_TMP/m_nooblig"; cp -a "$base" "$work"
  printf 'contract_id: PV-TEST-EMPTY\nobligations: []\n' > "$work/contracts/pv/test.contract.yaml"
  assert_fail "anti-vacuity failure: 0 lean_theorem" bash "$0" --root "$work"

  printf 'verify_contracts: self-test ok (8 checks passed)\n'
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
