#!/usr/bin/env bash
# Zero-dependency PV-LEAN-004 contract-to-theorem pairing verifier.
# Checks every contracts/pv/**/*.contract.yaml has a valid contract_id and
# module, every obligation declares a non-empty lean_theorem, and every theorem
# appears in the active apl_axioms_subset block of the matching Axioms.lean.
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

axiom_has_theorem() {
  local ax_file="$1" thm="$2"
  THM="$thm" awk '
    BEGIN { in_subset = 0; blk = 0; found = 0; want = ENVIRON["THM"] }
    {
      line = $0
      while (blk > 0) {
        if (match(line, /-\//)) { line = substr(line, RSTART + 2); blk-- }
        else { line = ""; break }
      }
      while (match(line, /\/-/)) {
        pre = substr(line, 1, RSTART - 1)
        rest = substr(line, RSTART + 2)
        if (match(rest, /-\//)) { line = pre " " substr(rest, RSTART + 2) }
        else { line = pre; blk++; break }
      }
      sub(/--.*/, "", line)
      if (!in_subset) {
        if (line ~ /^[[:space:]]*apl_axioms_subset([[:space:]]|$)/) {
          in_subset = 1
          sub(/^[[:space:]]*apl_axioms_subset/, "", line)
        } else next
      }
      n = split(line, toks, /[[:space:]]+/)
      for (i = 1; i <= n; i++) if (toks[i] == want) { found = 1; exit }
    }
    END { exit !found }
  ' "$ax_file"
}

parse_contract() {
  awk '
    function trim(s) { gsub(/^[[:space:]]+|[[:space:]]+$/, "", s); return s }
    function unq(s) {
      s = trim(s)
      if ((s ~ /^".*"$/) || (s ~ /^'\''.*'\''$/)) s = substr(s, 2, length(s) - 2)
      return trim(s)
    }
    {
      line = $0; sub(/#.*/, "", line)
      if (line ~ /^[[:space:]]*$/) next
      if (line ~ /^contract_id:[[:space:]]*/) {
        val = line; sub(/^contract_id:[[:space:]]*/, "", val); cid = unq(val); next
      }
      if (line ~ /^module:[[:space:]]*/) {
        val = line; sub(/^module:[[:space:]]*/, "", val); mod = unq(val); next
      }
      if (line ~ /^obligations:/) { in_obs = 1; next }
      if (line ~ /^[^[:space:]]/) { in_obs = 0; next }
      if (!in_obs) next
      if (line ~ /^[[:space:]]*-[[:space:]]+/) {
        if (in_item && !item_has_thm) { print "ERR:unpaired obligation missing lean_theorem"; exit 2 }
        in_item = 1; item_has_thm = 0; obs++
      }
      if (line ~ /^[[:space:]]*(-[[:space:]]+)?lean_theorem:[[:space:]]*/) {
        if (!in_item) { print "ERR:lean_theorem outside obligation item"; exit 2 }
        val = line; sub(/^[[:space:]]*(-[[:space:]]+)?lean_theorem:[[:space:]]*/, "", val)
        thm = unq(val)
        if (thm == "" || thm !~ /^[A-Za-z0-9_.]+$/) { print "ERR:empty or invalid lean_theorem"; exit 2 }
        item_has_thm = 1; thms[++nt] = thm
      }
    }
    END {
      if (in_item && !item_has_thm) { print "ERR:unpaired obligation missing lean_theorem"; exit 2 }
      if (cid == "" || cid !~ /^[A-Za-z0-9._-]+$/) { print "ERR:missing or invalid contract_id"; exit 2 }
      if (mod == "") { print "ERR:missing module"; exit 2 }
      if (obs == 0 || nt == 0) { print "ERR:anti-vacuity failure: 0 lean_theorem entries"; exit 2 }
      print "MOD:" mod
      for (i = 1; i <= nt; i++) print "THM:" thms[i]
    }
  ' "$1"
}

verify_contracts() {
  local root="$1"
  local cdir="$root/contracts/pv"
  local ax_core="$root/core/Axioms.lean"
  local ax_math="$root/math/Axioms.lean"
  if [[ ! -d "$cdir" ]]; then die "missing contracts directory: $cdir"; fi
  if [[ ! -f "$ax_core" || ! -f "$ax_math" ]]; then die "missing Axioms.lean files"; fi

  local f parsed line mod ax_target thm files=0 thms=0
  while IFS= read -r -d '' f; do
    files=$((files + 1))
    if ! parsed="$(parse_contract "$f")"; then
      die "${parsed#ERR:} in $f"
    fi
    mod="" ; ax_target=""
    while IFS= read -r line; do
      case "$line" in
        MOD:*)
          mod="${line#MOD:}"
          if [[ "$mod" =~ ^AprenderLeanCore(\.[A-Za-z0-9_]+)*$ ]]; then ax_target="$ax_core"
          elif [[ "$mod" =~ ^AprenderLeanMath(\.[A-Za-z0-9_]+)*$ ]]; then ax_target="$ax_math"
          else die "unknown module '$mod' in $f"
          fi ;;
        THM:*)
          thm="${line#THM:}"
          thms=$((thms + 1))
          if ! axiom_has_theorem "$ax_target" "$thm"; then
            die "unverified lean_theorem '$thm' in $f (not in active apl_axioms_subset of $ax_target)"
          fi ;;
      esac
    done <<< "$parsed"
  done < <(find "$cdir" -type f -name '*.contract.yaml' -print0 | sort -z)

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
  printf 'apl_axioms_subset\n  AprenderLean.Core.ok\n' > "$base/core/Axioms.lean"
  printf 'apl_axioms_subset\n  AprenderLean.Math.ok\n' > "$base/math/Axioms.lean"
  printf 'contract_id: PV-TEST-001\nmodule: AprenderLeanCore\nobligations:\n  - id: o1\n    lean_theorem: AprenderLean.Core.ok # inline note\n' > "$base/contracts/pv/test.contract.yaml"

  bash "$0" --root "$base" >/dev/null
  work="$_SELF_TEST_TMP/m1"; cp -a "$base" "$work"; rm -f "$work/contracts/pv/test.contract.yaml"
  assert_fail "anti-vacuity failure: 0 contract.yaml" bash "$0" --root "$work"
  work="$_SELF_TEST_TMP/m2"; cp -a "$base" "$work"
  printf '  - id: o2\n    lean_theorem: AprenderLean.Core.missing\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"
  work="$_SELF_TEST_TMP/m3"; cp -a "$base" "$work"
  printf 'contract_id: "   "\nmodule: AprenderLeanCore\nobligations:\n  - lean_theorem: AprenderLean.Core.ok\n' > "$work/contracts/pv/test.contract.yaml"
  assert_fail "missing or invalid contract_id" bash "$0" --root "$work"
  work="$_SELF_TEST_TMP/m4"; cp -a "$base" "$work"
  printf 'apl_axioms_subset\n  AprenderLean.Core.ok_extra\n' > "$work/core/Axioms.lean"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"
  work="$_SELF_TEST_TMP/m5"; cp -a "$base" "$work"
  printf 'contract_id: PV-EMPTY\nmodule: AprenderLeanCore\nobligations: []\n' > "$work/contracts/pv/empty.contract.yaml"
  assert_fail "anti-vacuity failure: 0 lean_theorem entries" bash "$0" --root "$work"
  work="$_SELF_TEST_TMP/m6"; cp -a "$base" "$work"
  printf '  - id: blank\n    lean_theorem: ""\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "empty or invalid lean_theorem" bash "$0" --root "$work"
  work="$_SELF_TEST_TMP/m7"; cp -a "$base" "$work"
  printf '  - id: unproved\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unpaired obligation missing lean_theorem" bash "$0" --root "$work"
  work="$_SELF_TEST_TMP/m8"; cp -a "$base" "$work"
  printf '  - id: cross\n    lean_theorem: AprenderLean.Math.ok\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"
  work="$_SELF_TEST_TMP/m9"; cp -a "$base" "$work"
  printf 'apl_axioms_subset\n  /- AprenderLean.Core.ok -/\n' > "$work/core/Axioms.lean"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"
  printf 'verify_contracts: self-test ok (10 checks passed)\n'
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
