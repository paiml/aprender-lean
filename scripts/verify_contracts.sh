#!/usr/bin/env bash
# Zero-dependency PV-LEAN-004 contract-to-theorem pairing verifier.
# Checks every contracts/pv/*.contract.yaml has a non-empty contract_id,
# every obligation item declares a non-empty lean_theorem, and every
# lean_theorem appears as an exact theorem identifier inside an
# apl_axioms_subset block in core/Axioms.lean or math/Axioms.lean.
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
  WANT="$thm" awk '
    BEGIN {
      want = ENVIRON["WANT"]
      depth = 0
      in_list = 0
      found = 0
    }
    {
      raw = $0
      cleaned = ""
      len = length(raw)
      i = 1
      while (i <= len) {
        c2 = substr(raw, i, 2)
        if (depth > 0) {
          if (c2 == "/-") {
            depth++
            i += 2
          } else if (c2 == "-/") {
            depth--
            i += 2
          } else {
            i++
          }
        } else {
          if (c2 == "--") {
            break
          } else if (c2 == "/-") {
            depth++
            i += 2
          } else {
            cleaned = cleaned substr(raw, i, 1)
            i++
          }
        }
      }
      if (cleaned ~ /^[[:space:]]*$/) {
        next
      }
      if (cleaned ~ /^apl_axioms_subset([[:space:]]|$)/) {
        in_list = 1
        sub(/^apl_axioms_subset([[:space:]]+|$)/, "", cleaned)
      } else if (cleaned ~ /^[^[:space:]]/) {
        in_list = 0
      }
      if (in_list) {
        n = split(cleaned, toks, /[[:space:]]+/)
        for (j = 1; j <= n; j++) {
          if (toks[j] == want) {
            found = 1
            exit
          }
        }
      }
    }
    END { exit (found ? 0 : 1) }
  ' "$axioms_file"
}

extract_contract_theorems() {
  local f="$1"
  awk '
    BEGIN {
      in_oblig = 0
      in_item = 0
      item_has_thm = 0
      item_count = 0
      err = ""
    }
    {
      line = $0
      sub(/[[:space:]]*#.*$/, "", line)
      if (line ~ /^[[:space:]]*$/) {
        next
      }
      if (line ~ /^obligations:[[:space:]]*$/) {
        in_oblig = 1
        next
      }
      if (line ~ /^obligations:[[:space:]]*\[[[:space:]]*\][[:space:]]*$/) {
        in_oblig = 0
        next
      }
      if (in_oblig && line ~ /^[^[:space:]-]/) {
        if (in_item && !item_has_thm) {
          err = "unpaired obligation (missing lean_theorem)"
          exit 2
        }
        in_oblig = 0
        in_item = 0
        next
      }
      if (!in_oblig) {
        next
      }
      if (line ~ /^[[:space:]]*-[[:space:]]+/) {
        if (in_item && !item_has_thm) {
          err = "unpaired obligation (missing lean_theorem)"
          exit 2
        }
        in_item = 1
        item_has_thm = 0
        item_count++
        rest = line
        sub(/^[[:space:]]*-[[:space:]]+/, "", rest)
        if (rest ~ /^lean_theorem:/) {
          val = rest
          sub(/^lean_theorem:[[:space:]]*/, "", val)
          gsub(/["'\'']/, "", val)
          gsub(/^[[:space:]]+|[[:space:]]+$/, "", val)
          if (val == "") {
            err = "empty lean_theorem"
            exit 2
          }
          item_has_thm = 1
          print val
        }
        next
      }
      if (in_item && line ~ /^[[:space:]]+lean_theorem:/) {
        val = line
        sub(/^[[:space:]]+lean_theorem:[[:space:]]*/, "", val)
        gsub(/["'\'']/, "", val)
        gsub(/^[[:space:]]+|[[:space:]]+$/, "", val)
        if (val == "") {
          err = "empty lean_theorem"
          exit 2
        }
        if (item_has_thm) {
          err = "duplicate lean_theorem in obligation"
          exit 2
        }
        item_has_thm = 1
        print val
      }
    }
    END {
      if (err != "") {
        print err > "/dev/stderr"
        exit 2
      }
      if (in_item && !item_has_thm) {
        print "unpaired obligation (missing lean_theorem)" > "/dev/stderr"
        exit 2
      }
      if (item_count == 0) {
        print "anti-vacuity failure: 0 lean_theorem entries" > "/dev/stderr"
        exit 2
      }
    }
  ' "$f"
}

verify_contracts() {
  local root="$1"
  local cdir="$root/contracts/pv"
  local ax_core="$root/core/Axioms.lean"
  local ax_math="$root/math/Axioms.lean"
  if [[ ! -d "$cdir" ]]; then die "missing contracts directory: $cdir"; fi
  if [[ ! -f "$ax_core" ]]; then die "missing core/Axioms.lean: $ax_core"; fi
  if [[ ! -f "$ax_math" ]]; then die "missing math/Axioms.lean: $ax_math"; fi

  local entry base
  while IFS= read -r entry; do
    base="$(basename -- "$entry")"
    if [[ ! -f "$entry" || -L "$entry" || "$base" != *.contract.yaml ]]; then
      die "unexpected entry in $cdir: $base (only regular *.contract.yaml files allowed)"
    fi
  done < <(find "$cdir" -mindepth 1 -maxdepth 1 | sort)

  local f cid thm extracted err_msg files=0 thms=0 file_thms=0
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

    if ! extracted="$(extract_contract_theorems "$f" 2>&1)"; then
      err_msg="$extracted"
      die "$err_msg in $f"
    fi

    file_thms=0
    while IFS= read -r thm; do
      if [[ -z "$thm" ]]; then continue; fi
      file_thms=$((file_thms + 1))
      thms=$((thms + 1))
      if ! has_exact_theorem "$thm" "$ax_core" && ! has_exact_theorem "$thm" "$ax_math"; then
        die "unverified lean_theorem '$thm' in $f (not in core/Axioms.lean or math/Axioms.lean)"
      fi
    done <<< "$extracted"
    if [[ "$file_thms" -eq 0 ]]; then
      die "anti-vacuity failure: 0 lean_theorem entries in $f"
    fi
  done < <(find "$cdir" -mindepth 1 -maxdepth 1 -type f -name '*.contract.yaml' | sort)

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
  printf 'apl_axioms_subset\n  AprenderLean.Core.ok_exact\n  -- AprenderLean.Core.line_commented\n  /- AprenderLean.Core.block_commented -/\n  /- /- nested -/ AprenderLean.Core.nested_commented -/\n\ntheorem after_list : True := trivial\n' > "$base/core/Axioms.lean"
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

  # 3. Missing core/Axioms.lean fails
  work="$_SELF_TEST_TMP/m_nocore"; cp -a "$base" "$work"; rm -f -- "$work/core/Axioms.lean"
  assert_fail "missing core/Axioms.lean" bash "$0" --root "$work"

  # 4. Missing math/Axioms.lean fails
  work="$_SELF_TEST_TMP/m_nomath"; cp -a "$base" "$work"; rm -f -- "$work/math/Axioms.lean"
  assert_fail "missing math/Axioms.lean" bash "$0" --root "$work"

  # 5. 0 contract files fails (anti-vacuity)
  work="$_SELF_TEST_TMP/m_zero"; cp -a "$base" "$work"; rm -f -- "$work/contracts/pv/test.contract.yaml"
  assert_fail "anti-vacuity failure: 0 contract.yaml" bash "$0" --root "$work"

  # 6. Unexpected non-.contract.yaml file fails
  work="$_SELF_TEST_TMP/m_badext"; cp -a "$base" "$work"
  printf 'contract_id: PV-BAD\n' > "$work/contracts/pv/stray.yml"
  assert_fail "unexpected entry" bash "$0" --root "$work"

  # 7. Unexpected subdirectory in contracts/pv fails
  work="$_SELF_TEST_TMP/m_subdir"; cp -a "$base" "$work"
  mkdir -p "$work/contracts/pv/nested"
  assert_fail "unexpected entry" bash "$0" --root "$work"

  # 8. Missing theorem fails
  work="$_SELF_TEST_TMP/m_missing_thm"; cp -a "$base" "$work"
  printf '  - id: o3\n    lean_theorem: AprenderLean.Core.missing\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"

  # 9. Prefix/substring theorem fails (must be exact identifier)
  work="$_SELF_TEST_TMP/m_prefix"; cp -a "$base" "$work"
  printf '  - id: o4\n    lean_theorem: AprenderLean.Core.ok\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"

  # 10. Self-matching apl_axioms_subset keyword fails
  work="$_SELF_TEST_TMP/m_keyword"; cp -a "$base" "$work"
  printf '  - id: o_kw\n    lean_theorem: apl_axioms_subset\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"

  # 11. Theorem inside -- line comment fails
  work="$_SELF_TEST_TMP/m_linecmt"; cp -a "$base" "$work"
  printf '  - id: o_lc\n    lean_theorem: AprenderLean.Core.line_commented\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"

  # 12. Theorem inside /- ... -/ and nested /- /- ... -/ ... -/ block comments fails
  work="$_SELF_TEST_TMP/m_blkcmt"; cp -a "$base" "$work"
  printf '  - id: o_bc\n    lean_theorem: AprenderLean.Core.block_commented\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"

  work="$_SELF_TEST_TMP/m_nstcmt"; cp -a "$base" "$work"
  printf '  - id: o_nc\n    lean_theorem: AprenderLean.Core.nested_commented\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"

  # 13. Token after top-level declaration terminates apl_axioms_subset fails
  work="$_SELF_TEST_TMP/m_afterlist"; cp -a "$base" "$work"
  printf '  - id: o_al\n    lean_theorem: after_list\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unverified lean_theorem" bash "$0" --root "$work"

  # 14. Empty lean_theorem fails
  work="$_SELF_TEST_TMP/m_empty_thm"; cp -a "$base" "$work"
  printf '  - id: o5\n    lean_theorem:\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "empty lean_theorem" bash "$0" --root "$work"

  # 15. Missing contract_id fails
  work="$_SELF_TEST_TMP/m_nocid"; cp -a "$base" "$work"
  printf 'obligations:\n  - lean_theorem: AprenderLean.Core.ok_exact\n' > "$work/contracts/pv/test.contract.yaml"
  assert_fail "missing contract_id" bash "$0" --root "$work"

  # 16. Contract file with 0 obligations fails
  work="$_SELF_TEST_TMP/m_nooblig"; cp -a "$base" "$work"
  printf 'contract_id: PV-TEST-EMPTY\nobligations: []\n' > "$work/contracts/pv/test.contract.yaml"
  assert_fail "anti-vacuity failure: 0 lean_theorem" bash "$0" --root "$work"

  # 17. Unpaired obligation (omitted or misspelled lean_theorem) fails even when another obligation is valid
  work="$_SELF_TEST_TMP/m_unpaired"; cp -a "$base" "$work"
  printf '  - id: o_unpaired\n    lean_theorm: AprenderLean.Core.ok_exact\n' >> "$work/contracts/pv/test.contract.yaml"
  assert_fail "unpaired obligation" bash "$0" --root "$work"

  printf 'verify_contracts: self-test ok (18 checks passed)\n'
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
