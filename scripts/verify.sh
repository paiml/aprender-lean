#!/usr/bin/env bash
# Sovereign 5-layer verification + 100% coverage gate for aprender-lean:
#   1. Zero-warning `lake build` (+ zero `sorry`/`admit`/`sorryAx`/escape source scan, strict package tree hygiene, anti-vacuity)
#   2. 100% coverage gate (theorem->Axioms bijection, macro->example elaboration, def->theorem coverage)
#      + standalone `Axioms.lean` kernel `apl_no_custom_axioms` & 1-to-1 loaded-module completeness gate
#        (only propext, Classical.choice, Quot.sound; verified against negative kernel tests)
#   3. Independent kernel replay (`leanexport` + `leanchecker --silent --from-export`)
#   4. PV-LEAN-004 contract-to-theorem pairing (`scripts/verify_contracts.sh`)
#   5. Provable README & hero SVG falsification (`scripts/verify_readme.sh`)
set -euo pipefail

die() { printf 'verify: error: %s\n' "$*" >&2; exit 1; }

_TMP_FILES=()
_SELF_TEST_TMP=""
cleanup() {
  local f stmp
  stmp="${_SELF_TEST_TMP:-}"
  _SELF_TEST_TMP=""
  for f in "${_TMP_FILES[@]:-}"; do
    if [[ -n "$f" ]]; then rm -f -- "$f"; fi
  done
  _TMP_FILES=()
  if [[ -n "$stmp" && "$stmp" != "/" ]]; then rm -rf -- "${stmp:?}"; fi
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

run_in_dir() {
  local target_dir="$1"
  shift
  if [[ ! -d "$target_dir" ]]; then die "directory missing: $target_dir"; fi
  (
    cd -- "$target_dir" || exit 1
    "$@"
  )
}

check_core_imports() {
  local f="$1" rc=0
  awk '
    BEGIN { blk = 0; state = 0; hit = 0 }
    {
      line = $0; out = ""; i = 1; len = length(line)
      while (i <= len) {
        c2 = substr(line, i, 2)
        if (blk > 0) {
          if (c2 == "/-") { blk++; i += 2 }
          else if (c2 == "-/") { blk--; i += 2 }
          else { i++ }
        } else {
          if (c2 == "--") { break }
          else if (c2 == "/-") { blk++; out = out " "; i += 2 }
          else { out = out substr(line, i, 1); i++ }
        }
      }
      gsub(/«/, " «", out)
      gsub(/»/, "» ", out)
      n = split(out, toks, /[[:space:]]+/)
      for (k = 1; k <= n; k++) {
        t = toks[k]
        if (t == "") continue
        if (state == 0) {
          if (t == "import") state = 1
        } else if (state == 1) {
          if (t == "all") { state = 2; continue }
          if (t ~ /^(«)?(Mathlib|Cslib)(\.|»|$)/) { hit = 1; exit }
          state = (t == "import" ? 1 : 0)
        } else if (state == 2) {
          if (t ~ /^(«)?(Mathlib|Cslib)(\.|»|$)/) { hit = 1; exit }
          state = (t == "import" ? 1 : 0)
        }
      }
    }
    END { exit (hit ? 10 : 0) }
  ' < "$f" || rc=$?
  if [[ "$rc" -eq 10 ]]; then
    die "AprenderLeanCore: forbidden Mathlib/Cslib import in pure core file $f"
  elif [[ "$rc" -ne 0 ]]; then
    die "AprenderLeanCore: import scanner failed (rc=$rc) on $f"
  fi
}

is_valid_lean_ident() {
  local seg="$1"
  case "$seg" in
    ""|*$'\n'*) return 1 ;;
    [ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_]*)
      case "$seg" in
        *[!ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_]*) return 1 ;;
        *) return 0 ;;
      esac ;;
    *) return 1 ;;
  esac
}

check_package_tree() {
  local src_dir="$1" pkg_name="$2" expected_out="$3"
  local root_file="$src_dir/$pkg_name.lean"
  local raw_list unsorted f rel sub stem seg
  local -a segs=()
  if [[ ! -d "$src_dir" ]]; then die "package directory missing: $src_dir"; fi
  if [[ -L "$root_file" ]]; then die "$pkg_name: symlinked .lean path forbidden: $root_file"; fi
  if [[ ! -f "$root_file" ]]; then die "$pkg_name: missing root module $root_file"; fi

  raw_list="$(mktemp "${TMPDIR:-/tmp}/apl-tree-XXXXXX.bin")"; _TMP_FILES+=("$raw_list")
  unsorted="$(mktemp "${TMPDIR:-/tmp}/apl-exp-raw-XXXXXX.txt")"; _TMP_FILES+=("$unsorted")
  if ! find "$src_dir" \( -name '.lake' -o -name '.git' \) -prune -o -name '*.lean' -print0 > "$raw_list"; then
    die "$pkg_name: find failed while scanning $src_dir"
  fi

  while IFS= read -r -d '' f; do
    if [[ -L "$f" ]]; then
      die "$pkg_name: symlinked .lean path forbidden: $f"
    fi
    if [[ ! -f "$f" ]]; then
      die "$pkg_name: non-regular .lean path forbidden: $f"
    fi
    rel="${f#"$src_dir/"}"
    case "$rel" in
      *$'\n'*) die "$pkg_name: newline in .lean path forbidden" ;;
    esac
    if [[ "$rel" == "$pkg_name.lean" ]]; then
      printf '%s\n' "$pkg_name" >> "$unsorted"
    elif [[ "$rel" == "Axioms.lean" || "$rel" == "lakefile.lean" ]]; then
      continue
    elif [[ "$rel" == "$pkg_name/"* ]]; then
      sub="${rel#"$pkg_name/"}"
      stem="${sub%.lean}"
      IFS='/' read -r -a segs <<< "$stem"
      if [[ "${#segs[@]}" -eq 0 ]]; then
        die "$pkg_name: invalid Lean module path segment in $rel"
      fi
      for seg in "${segs[@]}"; do
        if ! is_valid_lean_ident "$seg"; then
          die "$pkg_name: invalid Lean module path segment in $rel"
        fi
      done
      printf '%s.%s\n' "$pkg_name" "${stem//\//.}" >> "$unsorted"
    else
      die "$pkg_name: stray .lean file outside $src_dir/$pkg_name/: $rel"
    fi
  done < "$raw_list"

  LC_ALL=C sort -u -- "$unsorted" > "$expected_out"
  if [[ ! -s "$expected_out" ]]; then
    die "$pkg_name: anti-vacuity failure: found 0 Lean modules under $src_dir"
  fi
}

check_loaded_modules() {
  local root_mod="$1" axioms_rel="$2" expected_file="$3" ax_out="$4"
  local loaded_file missing unexpected
  loaded_file="$(mktemp "${TMPDIR:-/tmp}/apl-loaded-XXXXXX.txt")"; _TMP_FILES+=("$loaded_file")
  awk '/^APL-LOADED-MODULE[[:space:]]+/ { print $2 }' < "$ax_out" | LC_ALL=C sort -u > "$loaded_file"
  if [[ ! -s "$loaded_file" ]]; then
    die "$root_mod: kernel emitted 0 APL-LOADED-MODULE entries (apl_no_custom_axioms missing or commented out in $axioms_rel)"
  fi
  missing="$(LC_ALL=C comm -23 -- "$expected_file" "$loaded_file")"
  if [[ -n "$missing" ]]; then
    die "$root_mod: unimported module (not loaded by $axioms_rel): $missing"
  fi
  unexpected="$(LC_ALL=C comm -13 -- "$expected_file" "$loaded_file")"
  if [[ -n "$unexpected" ]]; then
    die "$root_mod: unexpected loaded module under $root_mod: $unexpected"
  fi
}

verify_kernel_negative_guards() {
  local pkg_dir="$1" src_dir="$2" root_mod="$3" axioms_rel="$4" lake_bin="$5"
  local neg_out prefix_src
  neg_out="$(mktemp "${TMPDIR:-/tmp}/apl-neg-XXXXXX.log")"; _TMP_FILES+=("$neg_out")
  prefix_src="$(sed '/^apl_no_custom_axioms /,$d' -- "$src_dir/Axioms.lean")"

  if printf '%s\naxiom _apl_neg_local : False\napl_no_custom_axioms %s\n' "$prefix_src" "$root_mod" \
    | run_in_dir "$pkg_dir" "$lake_bin" env lean --stdin >"$neg_out" 2>&1; then
    die "$root_mod: negative kernel test failed: local axiom was accepted"
  fi
  if ! grep -qF -- "FORBIDDEN-AXIOM" "$neg_out"; then
    cat -- "$neg_out" >&2
    die "$root_mod: negative kernel test did not report FORBIDDEN-AXIOM"
  fi

  if printf '%s\n' "$prefix_src" | grep -vE "^import[[:space:]]+${root_mod}([[:space:]]|$)" \
    | { cat; printf '\napl_no_custom_axioms %s\n' "$root_mod"; } \
    | run_in_dir "$pkg_dir" "$lake_bin" env lean --stdin >"$neg_out" 2>&1; then
    die "$root_mod: negative kernel test failed: missing root import was accepted"
  fi
  if ! grep -qF -- "MISSING-ROOT-IMPORT" "$neg_out"; then
    cat -- "$neg_out" >&2
    die "$root_mod: negative kernel test did not report MISSING-ROOT-IMPORT"
  fi
  printf 'verify: ok [%s] kernel negative guards (FORBIDDEN-AXIOM + MISSING-ROOT-IMPORT)\n' "$root_mod"
}

check_lean_sources() {
  local pkg_dir="$1" pkg_name="$2" count=0 f
  local -a scan_targets=()
  if [[ ! -d "$pkg_dir" ]]; then die "package directory missing: $pkg_dir"; fi
  if [[ -f "$pkg_dir/$pkg_name.lean" ]]; then scan_targets+=("$pkg_dir/$pkg_name.lean"); fi
  if [[ -d "$pkg_dir/$pkg_name" ]]; then scan_targets+=("$pkg_dir/$pkg_name"); fi
  if [[ "${#scan_targets[@]}" -eq 0 ]]; then
    die "$pkg_name: anti-vacuity failure: found 0 Lean source files under $pkg_dir/$pkg_name"
  fi
  while IFS= read -r -d '' f; do
    count=$((count + 1))
    if grep -nE '(^|[^A-Za-z0-9_])(sorry|admit|sorryAx|native_decide|ofReduceBool|trustCompiler|unsafe|implemented_by|extern)([^A-Za-z0-9_]|$)' -- "$f" | grep -vE '^[0-9]+:[[:space:]]*--' >/dev/null 2>&1; then
      die "$pkg_name: forbidden escape/trust token in $f"
    fi
    if [[ "$pkg_name" == "AprenderLeanCore" ]]; then
      check_core_imports "$f"
    fi
  done < <(find "${scan_targets[@]}" -type f -name '*.lean' -print0 2>/dev/null)
  if [[ "$count" -eq 0 ]]; then
    die "$pkg_name: anti-vacuity failure: found 0 Lean source files under $pkg_dir/$pkg_name"
  fi
  printf 'verify: ok %s source scan (%d Lean files, 0 escapes)\n' "$pkg_name" "$count"
}

check_coverage() {
  local pkg_dir="$1" pkg_name="$2" axioms_file="$1/Axioms.lean"
  local thm_count=0 macro_count=0 def_count=0 thm m d f
  local -a scan_targets=()
  if [[ ! -f "$axioms_file" ]]; then die "$pkg_name: missing $axioms_file"; fi
  if [[ -f "$pkg_dir/$pkg_name.lean" ]]; then scan_targets+=("$pkg_dir/$pkg_name.lean"); fi
  if [[ -d "$pkg_dir/$pkg_name" ]]; then scan_targets+=("$pkg_dir/$pkg_name"); fi
  if [[ "${#scan_targets[@]}" -eq 0 ]]; then
    die "$pkg_name: anti-vacuity failure: found 0 Lean source files under $pkg_dir/$pkg_name"
  fi

  # 1. 100% theorem -> Axioms.lean bijection + kernel custom-axiom guard
  if ! grep -qE "^apl_no_custom_axioms[[:space:]]+${pkg_name}([[:space:]]|$)" -- "$axioms_file"; then
    die "$pkg_name: missing apl_no_custom_axioms ${pkg_name} in $axioms_file"
  fi
  while IFS= read -r thm; do
    if [[ -z "$thm" ]]; then continue; fi
    thm_count=$((thm_count + 1))
    if ! grep -qE "(^|[[:space:].])${thm}([[:space:]]|$)" -- "$axioms_file"; then
      die "$pkg_name: uncovered theorem (missing from Axioms.lean): $thm"
    fi
  done < <(find "${scan_targets[@]}" -type f -name '*.lean' -exec grep -hE '^theorem[[:space:]]+[A-Za-z0-9_.]' {} + 2>/dev/null | awk '{print $2}')

  if [[ "$thm_count" -eq 0 ]]; then
    die "$pkg_name: anti-vacuity failure: found 0 theorems under $pkg_dir/$pkg_name"
  fi

  # 2. 100% macro -> elaborated example coverage
  while IFS= read -r f; do
    while IFS= read -r m; do
      if [[ -z "$m" ]]; then continue; fi
      macro_count=$((macro_count + 1))
      if ! awk -v pat="$m" '/^example[[:space:]]/{in_ex=1} in_ex && index($0, pat){found=1} END{exit(found?0:1)}' "$f"; then
        die "$pkg_name: uncovered tactic macro (no elaborated example in $f): $m"
      fi
    done < <(grep -E '^macro[[:space:]]+"[A-Za-z0-9_]+"' -- "$f" 2>/dev/null | sed -E 's/^macro[[:space:]]+"([^"]+)".*/\1/')
  done < <(find "${scan_targets[@]}" -type f -name '*.lean' 2>/dev/null)

  # 3. 100% public def -> theorem/spec coverage
  while IFS= read -r d; do
    if [[ -z "$d" ]]; then continue; fi
    def_count=$((def_count + 1))
    local short="${d##*.}"
    if ! find "${scan_targets[@]}" -type f -name '*.lean' -exec grep -qE "(^|[^A-Za-z0-9_])${short}([^A-Za-z0-9_]|$)" {} + 2>/dev/null; then
      die "$pkg_name: uncovered definition: $d"
    fi
    local refs
    refs="$(find "${scan_targets[@]}" -type f -name '*.lean' -exec grep -hE "(^|[^A-Za-z0-9_])${short}([^A-Za-z0-9_]|$)" {} + 2>/dev/null | grep -vcE '^[[:space:]]*(--|def[[:space:]]|noncomputable[[:space:]]+def[[:space:]])' || true)"
    if [[ "${refs:-0}" -eq 0 ]]; then
      die "$pkg_name: uncovered definition (referenced in 0 theorems/proofs): $d"
    fi
  done < <(find "${scan_targets[@]}" -type f -name '*.lean' -exec grep -hE '^(noncomputable[[:space:]]+)?def[[:space:]]+[A-Za-z0-9_.]' {} + 2>/dev/null | awk '{if ($1=="noncomputable") print $3; else print $2}')

  printf 'verify: ok %s 100%% coverage (%d/%d theorems in Axioms.lean, %d/%d macros elaborated, %d/%d defs covered)\n' \
    "$pkg_name" "$thm_count" "$thm_count" "$macro_count" "$macro_count" "$def_count" "$def_count"
}

check_build_log() {
  local log="$1" pkg_name="$2"
  if [[ ! -s "$log" ]]; then die "$pkg_name: build log is empty (anti-vacuity)"; fi
  if grep -E '^warning: (core/)?AprenderLean' -- "$log" >/dev/null 2>&1; then
    grep -E '^warning: (core/)?AprenderLean' -- "$log" >&2
    die "$pkg_name: warnings are forbidden in AprenderLean/"
  fi
  if grep -E '^error:' -- "$log" >/dev/null 2>&1; then
    grep -E '^error:' -- "$log" >&2
    die "$pkg_name: build log contains error lines"
  fi
}

now_ms() {
  local ms
  if [[ -r /proc/uptime ]]; then
    LC_ALL=C awk '{printf "%.0f\n", $1 * 1000}' /proc/uptime
    return
  fi
  ms="$(date +%s%3N 2>/dev/null || true)"
  if [[ "$ms" =~ ^[0-9]+$ ]]; then printf '%s\n' "$ms"; return; fi
  if [[ -n "${EPOCHREALTIME:-}" ]]; then
    LC_ALL=C awk -v t="$EPOCHREALTIME" 'BEGIN {gsub(/,/, ".", t); printf "%.0f\n", t * 1000}'
    return
  fi
  printf '%s\n' "$(( $(date +%s) * 1000 ))"
}

verify_package() {
  local pkg_dir="$1" src_dir="$2" root_mod="$3" axioms_rel="$4" lake_bin="$5"
  local log exp_file expected_mods ax_out
  expected_mods="$(mktemp "${TMPDIR:-/tmp}/apl-exp-mods-XXXXXX.txt")"; _TMP_FILES+=("$expected_mods")
  ax_out="$(mktemp "${TMPDIR:-/tmp}/apl-axioms-XXXXXX.log")"; _TMP_FILES+=("$ax_out")
  check_lean_sources "$src_dir" "$root_mod"
  check_package_tree "$src_dir" "$root_mod" "$expected_mods"
  check_coverage "$src_dir" "$root_mod"

  log="$(mktemp "${TMPDIR:-/tmp}/apl-build-XXXXXX.log")"; _TMP_FILES+=("$log")
  exp_file="$(mktemp "${TMPDIR:-/tmp}/apl-export-XXXXXX.out")"; _TMP_FILES+=("$exp_file")

  printf 'verify: [%s] 1/3 lake build (zero warnings)...\n' "$root_mod"
  local t0 t1 elapsed_ms
  t0="$(now_ms)"
  if ! run_in_dir "$pkg_dir" "$lake_bin" build "$root_mod" >"$log" 2>&1; then
    while IFS= read -r line; do printf '%s\n' "$line" >&2; done < "$log"
    die "$root_mod: lake build failed"
  fi
  t1="$(now_ms)"
  elapsed_ms=$((t1 - t0))
  check_build_log "$log" "$root_mod"
  if [[ "$root_mod" == "AprenderLeanCore" && "$elapsed_ms" -ge "$MAX_CORE_MS" ]]; then
    die "$root_mod: exceeded Core build budget (${elapsed_ms}ms >= ${MAX_CORE_MS}ms)"
  fi
  printf 'verify: ok [%s] lake build (0 warnings, %dms)\n' "$root_mod" "$elapsed_ms"

  printf 'verify: [%s] 2/3 %s...\n' "$root_mod" "$axioms_rel"
  if ! run_in_dir "$pkg_dir" "$lake_bin" env lean "$axioms_rel" >"$ax_out" 2>&1; then
    cat -- "$ax_out" >&2
    die "$root_mod: $axioms_rel failed"
  fi
  check_loaded_modules "$root_mod" "$axioms_rel" "$expected_mods" "$ax_out"
  if [[ "$root_mod" == "AprenderLeanCore" ]]; then
    verify_kernel_negative_guards "$pkg_dir" "$src_dir" "$root_mod" "$axioms_rel" "$lake_bin"
  fi
  printf 'verify: ok [%s] %s\n' "$root_mod" "$axioms_rel"

  printf 'verify: [%s] 3/3 leanexport + leanchecker --from-export...\n' "$root_mod"
  if ! run_in_dir "$pkg_dir" "$lake_bin" env leanexport "$root_mod" >"$exp_file"; then
    die "$root_mod: leanexport failed"
  fi
  if [[ ! -s "$exp_file" ]]; then die "$root_mod: leanexport produced empty export"; fi
  if ! run_in_dir "$pkg_dir" "$lake_bin" env leanchecker --silent --from-export "$exp_file"; then
    die "$root_mod: leanchecker failed"
  fi
  printf 'verify: ok [%s] leanexport + leanchecker\n' "$root_mod"
}

PASS_COUNT=0

assert_fail() {
  local want="$1" err
  shift
  if err="$("$@" 2>&1 >/dev/null)"; then
    die "self-test: expected failure ($want) but succeeded"
  fi
  if ! grep -qF -- "$want" <<< "$err"; then
    die "self-test: expected stderr '$want', got: $err"
  fi
  PASS_COUNT=$((PASS_COUNT + 1))
}

run_self_test() {
  unset MAX_CORE_MS
  PASS_COUNT=0
  local root eqroot nl_file fake_lake_ok fake_lake_warn fake_lake_ax fake_lake_chk
  _SELF_TEST_TMP="$(mktemp -d)"
  if [[ -z "$_SELF_TEST_TMP" || "$_SELF_TEST_TMP" == "/" ]]; then die "mktemp failed"; fi
  root="$_SELF_TEST_TMP/repo"
  mkdir -p "$root/core/AprenderLeanCore" "$root/math/AprenderLeanMath" "$root/empty/core" "$root/contracts/pv" "$root/scripts"

  printf '%s\n' 'import AprenderLeanCore.A' > "$root/core/AprenderLeanCore.lean"
  printf 'def helper (x : Nat) : Nat := x\ntheorem ok (x : Nat) : helper x = x := rfl\nmacro "m_ok" : tactic => `(tactic| trivial)\nexample : True := by m_ok\n' > "$root/core/AprenderLeanCore/A.lean"
  printf '%s\n' 'import AprenderLeanMath.A' > "$root/math/AprenderLeanMath.lean"
  printf 'theorem ok : True := trivial\n' > "$root/math/AprenderLeanMath/A.lean"
  printf 'import AprenderLeanCore\napl_no_custom_axioms AprenderLeanCore\napl_axioms_subset\n  AprenderLean.Core.ok\n' > "$root/core/Axioms.lean"
  printf 'import AprenderLeanMath\napl_no_custom_axioms AprenderLeanMath\napl_axioms_subset\n  AprenderLean.Math.ok\n' > "$root/math/Axioms.lean"
  cp -- "$SCRIPT_DIR/verify_contracts.sh" "$root/scripts/verify_contracts.sh"
  printf 'contract_id: PV-SELF-TEST\nobligations:\n  - id: o1\n    lean_theorem: AprenderLean.Core.ok\n' > "$root/contracts/pv/test.contract.yaml"

  fake_lake_ok="$_SELF_TEST_TMP/lake-ok"
  cat > "$fake_lake_ok" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
strip_lean_comments() {
  awk '
    BEGIN { blk = 0 }
    {
      line = $0; out = ""; i = 1; len = length(line)
      while (i <= len) {
        c2 = substr(line, i, 2)
        if (blk > 0) {
          if (c2 == "/-") { blk++; i += 2 }
          else if (c2 == "-/") { blk--; i += 2 }
          else { i++ }
        } else {
          if (c2 == "--") { break }
          else if (c2 == "/-") { blk++; out = out " "; i += 2 }
          else { out = out substr(line, i, 1); i++ }
        }
      }
      print out
    }
  '
}
case "$1" in
  build) echo "Build completed successfully." ;;
  env)
    shift
    case "$1" in
      lean)
        shift
        if [[ "${1:-}" == "--stdin" ]]; then
          src="$(strip_lean_comments)"
          if grep -qE '(^|[[:space:]])axiom[[:space:]]+_apl_neg_local' <<< "$src"; then
            echo "FORBIDDEN-AXIOM AprenderLeanCore: [(_apl_neg_local, Axioms)]" >&2
            exit 1
          fi
          if ! grep -qE '^import[[:space:]]+AprenderLean(Core|Math)([[:space:]]|$)' <<< "$src"; then
            echo "MISSING-ROOT-IMPORT AprenderLeanCore" >&2
            exit 1
          fi
          exit 0
        fi
        ax_file="$1"
        src="$(strip_lean_comments < "$ax_file")"
        pkg="$(awk '/^[[:space:]]*apl_no_custom_axioms[[:space:]]+/ { print $2; exit }' <<< "$src")"
        if [[ -z "$pkg" ]]; then exit 0; fi
        if ! grep -qE "^[[:space:]]*import[[:space:]]+${pkg}([[:space:]]|$)" <<< "$src"; then
          echo "MISSING-ROOT-IMPORT $pkg" >&2
          exit 1
        fi
        echo "APL-LOADED-MODULE $pkg"
        root_dir="$(dirname -- "$ax_file")"
        if [[ -f "$root_dir/$pkg.lean" ]]; then
          strip_lean_comments < "$root_dir/$pkg.lean" \
            | awk -v p="$pkg" '$1 == "import" && index($2, p ".") == 1 { print "APL-LOADED-MODULE " $2 }'
        fi
        ;;
      leanexport) echo "#NS 1 0 AprenderLean" ;;
      leanchecker) [[ -s "$4" ]] ;;
    esac ;;
esac
EOF
  fake_lake_warn="$_SELF_TEST_TMP/lake-warn"
  printf '#!/usr/bin/env bash\necho "warning: core/AprenderLeanCore/A.lean:1:0: unused variable"\n' > "$fake_lake_warn"
  fake_lake_ax="$_SELF_TEST_TMP/lake-ax"
  printf '#!/usr/bin/env bash\ncase "$1" in build) echo "ok" ;; env) [[ "$2" != "lean" ]] ;; esac\n' > "$fake_lake_ax"
  fake_lake_chk="$_SELF_TEST_TMP/lake-chk"
  printf '#!/usr/bin/env bash\ncase "$1" in build) echo "ok" ;; env) case "$2" in lean) exec "%s" "$@" ;; leanexport) echo "x" ;; leanchecker) exit 1 ;; esac ;; esac\n' "$fake_lake_ok" > "$fake_lake_chk"
  chmod 0755 "$fake_lake_ok" "$fake_lake_warn" "$fake_lake_ax" "$fake_lake_chk"

  assert_fail "package directory missing" bash "$0" --root "$_SELF_TEST_TMP/missing" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  assert_fail "anti-vacuity failure: found 0 Lean source files" bash "$0" --root "$root/empty" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"

  printf 'theorem bad : False := sorry\n' > "$root/core/AprenderLeanCore/Bad.lean"
  assert_fail "forbidden escape/trust token" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf 'theorem bad_nd : True := by native_decide\n' > "$root/core/AprenderLeanCore/Bad.lean"
  assert_fail "forbidden escape/trust token" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf '@[inline, implemented_by foo]\ndef bad_ib : Nat := 0\n' > "$root/core/AprenderLeanCore/Bad.lean"
  assert_fail "forbidden escape/trust token" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf 'import Mathlib.Data.Real.Basic\n' > "$root/core/AprenderLeanCore/Bad.lean"
  assert_fail "forbidden Mathlib/Cslib import" env LC_ALL=C bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf 'public import Mathlib.Data.Real.Basic\n' > "$root/core/AprenderLeanCore/Bad.lean"
  assert_fail "forbidden Mathlib/Cslib import" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf '/- c -/ import /- n -/\n  «Mathlib».Foo\n' > "$root/core/AprenderLeanCore/Bad.lean"
  assert_fail "forbidden Mathlib/Cslib import" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf 'import«Mathlib».Data.Real.Basic\n' > "$root/core/AprenderLeanCore/Bad.lean"
  assert_fail "forbidden Mathlib/Cslib import" env LC_ALL=C bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf 'import all Cslib.Automata.DA\n' > "$root/core/AprenderLeanCore/Bad.lean"
  assert_fail "forbidden Mathlib/Cslib import" env LC_ALL=C bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf 'import «Init»import Mathlib.Data.Real.Basic\n' > "$root/core/AprenderLeanCore/Bad.lean"
  assert_fail "forbidden Mathlib/Cslib import" env LC_ALL=C bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  eqroot="$_SELF_TEST_TMP/dir=eq"; cp -a "$root" "$eqroot"
  assert_fail "forbidden Mathlib/Cslib import" env LC_ALL=C bash "$0" --root "$eqroot" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  rm -f -- "$root/core/AprenderLeanCore/Bad.lean"

  printf 'theorem bad_root : False := sorry\n' > "$root/core/AprenderLeanCore.lean"
  assert_fail "forbidden escape/trust token" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf 'theorem unpinned_root : True := trivial\n' > "$root/core/AprenderLeanCore.lean"
  assert_fail "uncovered theorem" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf '%s\n' 'import AprenderLeanCore.A' > "$root/core/AprenderLeanCore.lean"

  printf '%s\n' '-- unimported module' > "$root/core/AprenderLeanCore/OrphanMod.lean"
  assert_fail "unimported module" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf '%s\n' 'import AprenderLeanCore.A' '/-' 'import AprenderLeanCore.OrphanMod' '-/' > "$root/core/AprenderLeanCore.lean"
  assert_fail "unimported module" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf '%s\n' 'import AprenderLeanCore.A' > "$root/core/AprenderLeanCore.lean"
  rm -f -- "$root/core/AprenderLeanCore/OrphanMod.lean"

  printf '%s\n' '-- unimported math module' > "$root/math/AprenderLeanMath/OrphanMod.lean"
  assert_fail "unimported module" bash "$0" --root "$root" --math-only --skip-readme --lake "$fake_lake_ok"
  rm -f -- "$root/math/AprenderLeanMath/OrphanMod.lean"

  printf '%s\n' '-- stray file' > "$root/core/Orphan.lean"
  assert_fail "stray .lean file" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  rm -f -- "$root/core/Orphan.lean"

  mkdir -p "$root/math/Scratch"
  printf '%s\n' '-- stray math file' > "$root/math/Scratch/Orphan.lean"
  assert_fail "stray .lean file" bash "$0" --root "$root" --math-only --skip-readme --lake "$fake_lake_ok"
  rm -f -- "$root/math/Scratch/Orphan.lean"
  rmdir -- "$root/math/Scratch"

  ln -s "$root/core/AprenderLeanCore/A.lean" "$root/core/AprenderLeanCore/Link.lean"
  assert_fail "symlinked .lean path forbidden" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  rm -f -- "$root/core/AprenderLeanCore/Link.lean"

  printf '%s\n' '-- dotted basename' > "$root/core/AprenderLeanCore/Foo.Bar.lean"
  assert_fail "invalid Lean module path segment" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  rm -f -- "$root/core/AprenderLeanCore/Foo.Bar.lean"

  printf '%s\n' '-- regex metachar basename' > "$root/core/AprenderLeanCore/A[1].lean"
  assert_fail "invalid Lean module path segment" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  rm -f -- "$root/core/AprenderLeanCore/A[1].lean"

  nl_file="$root/core/AprenderLeanCore/A"$'\n'"Evil.lean"
  printf '%s\n' '-- newline basename' > "$nl_file"
  assert_fail "newline in .lean path forbidden" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  rm -f -- "$nl_file"

  printf 'import AprenderLeanCore\napl_axioms_subset\n  AprenderLean.Core.ok\n' > "$root/core/Axioms.lean"
  assert_fail "missing apl_no_custom_axioms" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf 'import AprenderLeanCore\n/-\napl_no_custom_axioms AprenderLeanCore\n-/\napl_axioms_subset\n  AprenderLean.Core.ok\n' > "$root/core/Axioms.lean"
  assert_fail "kernel emitted 0 APL-LOADED-MODULE entries" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf 'apl_no_custom_axioms AprenderLeanCore\napl_axioms_subset\n  AprenderLean.Core.ok\n' > "$root/core/Axioms.lean"
  assert_fail "Axioms.lean failed" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  printf 'import AprenderLeanCore\napl_no_custom_axioms AprenderLeanCore\napl_axioms_subset\n  AprenderLean.Core.ok\n' > "$root/core/Axioms.lean"

  printf 'theorem unpinned : True := trivial\n' > "$root/core/AprenderLeanCore/Unpinned.lean"
  assert_fail "uncovered theorem" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  rm -f -- "$root/core/AprenderLeanCore/Unpinned.lean"

  printf 'macro "m_dead" : tactic => `(tactic| trivial)\n' > "$root/core/AprenderLeanCore/DeadMacro.lean"
  assert_fail "uncovered tactic macro" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  rm -f -- "$root/core/AprenderLeanCore/DeadMacro.lean"

  printf 'def orphanDef (x : Nat) : Nat := x\n' > "$root/core/AprenderLeanCore/Orphan.lean"
  assert_fail "uncovered definition" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  rm -f -- "$root/core/AprenderLeanCore/Orphan.lean"

  assert_fail "warnings are forbidden" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_warn"
  assert_fail "exceeded Core build budget" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --max-core-ms 0 --lake "$fake_lake_ok"
  assert_fail "invalid --max-core-ms" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --max-core-ms 08 --lake "$fake_lake_ok"
  assert_fail "Axioms.lean failed" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ax"
  assert_fail "leanchecker failed" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_chk"
  assert_fail "missing scripts/check_kernel_bugs.sh" bash "$0" --root "$root" --core-only --skip-readme --lake "$fake_lake_ok"
  assert_fail "missing scripts/verify_readme.sh" bash "$0" --root "$root" --core-only --skip-kernel-bugs --lake "$fake_lake_ok"

  mv -- "$root/scripts/verify_contracts.sh" "$root/scripts/verify_contracts.sh.bak"
  assert_fail "missing scripts/verify_contracts.sh" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  mv -- "$root/scripts/verify_contracts.sh.bak" "$root/scripts/verify_contracts.sh"

  cp -- "$root/contracts/pv/test.contract.yaml" "$_SELF_TEST_TMP/test.contract.yaml.bak"
  printf 'contract_id: PV-TEST-BAD\nobligations:\n  - id: o_bad\n    lean_theorem: AprenderLean.Core.nope\n' > "$root/contracts/pv/test.contract.yaml"
  assert_fail "unverified lean_theorem" bash "$0" --root "$root" --core-only --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok"
  mv -- "$_SELF_TEST_TMP/test.contract.yaml.bak" "$root/contracts/pv/test.contract.yaml"

  bash "$SCRIPT_DIR/verify_contracts.sh" --self-test >/dev/null
  PASS_COUNT=$((PASS_COUNT + 1))
  bash "$SCRIPT_DIR/check_kernel_bugs.sh" --self-test >/dev/null
  PASS_COUNT=$((PASS_COUNT + 1))

  printf '%s\n' '-- import Mathlib.Data.Real.Basic' '/- /- nested -/ import Cslib.Foo -/' >> "$root/core/AprenderLeanCore/A.lean"
  env -u MAX_CORE_MS bash "$0" --root "$root" --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok" >/dev/null
  PASS_COUNT=$((PASS_COUNT + 1))
  env -u MAX_CORE_MS LC_ALL=C bash "$0" --root "$root" --skip-readme --skip-kernel-bugs --lake "$fake_lake_ok" >/dev/null
  PASS_COUNT=$((PASS_COUNT + 1))
  printf 'verify: self-test ok (%d checks passed)\n' "$PASS_COUNT"
}

SCRIPT_DIR="$(dirname -- "${BASH_SOURCE[0]}")"
ROOT="$(run_in_dir "$SCRIPT_DIR/.." pwd)"
LAKE_BIN="${LAKE_BIN:-lake}"
MAX_CORE_MS="${MAX_CORE_MS:-15000}"
CORE_ONLY=0
MATH_ONLY=0
SELF_TEST=0
SKIP_README=0
SKIP_KERNEL_BUGS=0

while [[ "$#" -gt 0 ]]; do
  case "$1" in
    --root) if [[ "$#" -lt 2 ]]; then die "--root requires a value"; fi; ROOT="$2"; shift 2 ;;
    --lake) if [[ "$#" -lt 2 ]]; then die "--lake requires a value"; fi; LAKE_BIN="$2"; shift 2 ;;
    --max-core-ms) if [[ "$#" -lt 2 ]]; then die "--max-core-ms requires a value"; fi; MAX_CORE_MS="$2"; shift 2 ;;
    --core-only) CORE_ONLY=1; shift ;;
    --math-only) MATH_ONLY=1; shift ;;
    --skip-readme) SKIP_README=1; shift ;;
    --skip-kernel-bugs) SKIP_KERNEL_BUGS=1; shift ;;
    --self-test) SELF_TEST=1; shift ;;
    *) die "unknown argument: $1" ;;
  esac
done

if [[ "$SELF_TEST" -eq 1 ]]; then run_self_test; exit 0; fi
case "$MAX_CORE_MS" in
  0) ;;
  [1-9]*)
    case "$MAX_CORE_MS" in
      *[!0-9]*) die "invalid --max-core-ms: $MAX_CORE_MS" ;;
      *) ;;
    esac ;;
  *) die "invalid --max-core-ms: $MAX_CORE_MS" ;;
esac
if ! command -v "$LAKE_BIN" >/dev/null 2>&1; then die "lake binary not found: $LAKE_BIN"; fi
if [[ "$MATH_ONLY" -eq 0 ]]; then verify_package "$ROOT" "$ROOT/core" "AprenderLeanCore" "core/Axioms.lean" "$LAKE_BIN"; fi
if [[ "$MATH_ONLY" -eq 0 && "$SKIP_KERNEL_BUGS" -eq 0 ]]; then
  if [[ ! -f "$ROOT/scripts/check_kernel_bugs.sh" ]]; then
    die "missing scripts/check_kernel_bugs.sh"
  fi
  bash "$ROOT/scripts/check_kernel_bugs.sh" --root "$ROOT" --lake "$LAKE_BIN"
fi
if [[ "$CORE_ONLY" -eq 0 ]]; then verify_package "$ROOT/math" "$ROOT/math" "AprenderLeanMath" "Axioms.lean" "$LAKE_BIN"; fi
if [[ ! -f "$ROOT/scripts/verify_contracts.sh" ]]; then
  die "missing scripts/verify_contracts.sh"
fi
bash "$ROOT/scripts/verify_contracts.sh" --root "$ROOT"
if [[ "$SKIP_README" -eq 0 ]]; then
  if [[ ! -f "$ROOT/scripts/verify_readme.sh" ]]; then
    die "missing scripts/verify_readme.sh"
  fi
  bash "$ROOT/scripts/verify_readme.sh" --root "$ROOT"
fi
printf 'verify: ALL GATES PASSED\n'
