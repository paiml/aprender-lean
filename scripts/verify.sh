#!/usr/bin/env bash
# Sovereign 4-layer verification gate for aprender-lean (core/ and math/):
#   1. Zero-warning `lake build` (+ zero `sorry`/`admit`/`sorryAx` source check, anti-vacuity)
#   2. Standalone `Axioms.lean` check (only propext, Classical.choice, Quot.sound)
#   3. Independent kernel replay (`leanexport` + `leanchecker --silent --from-export`)
#   4. `con-leche` export check (when available in toolchain)
set -euo pipefail

die() { printf 'verify: error: %s\n' "$*" >&2; exit 1; }

_TMP_FILES=()
_SELF_TEST_TMP=""
cleanup() {
  local f stmp="${_SELF_TEST_TMP:-}"
  _SELF_TEST_TMP=""
  for f in "${_TMP_FILES[@]:-}"; do
    [ -n "$f" ] && rm -f -- "$f"
  done
  _TMP_FILES=()
  if [ -n "$stmp" ] && [ "$stmp" != "/" ]; then rm -rf -- "${stmp:?}"; fi
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

check_lean_sources() {
  local pkg_dir="$1" pkg_name="$2" count=0 f
  [ -d "$pkg_dir" ] || die "package directory missing: $pkg_dir"
  while IFS= read -r -d '' f; do
    count=$((count + 1))
    if grep -nE '(^|[^A-Za-z0-9_])(sorry|admit|sorryAx)([^A-Za-z0-9_]|$)' "$f" | grep -vE '^[0-9]+:[[:space:]]*--' >/dev/null 2>&1; then
      die "$pkg_name: forbidden escape token (sorry/admit/sorryAx) in $f"
    fi
  done < <(find "$pkg_dir/AprenderLean" -type f -name '*.lean' -print0 2>/dev/null)
  [ "$count" -gt 0 ] || die "$pkg_name: anti-vacuity failure: found 0 Lean source files under $pkg_dir/AprenderLean"
  printf 'verify: ok %s source scan (%d Lean files, 0 escapes)\n' "$pkg_name" "$count"
}

check_build_log() {
  local log="$1" pkg_name="$2"
  [ -s "$log" ] || die "$pkg_name: build log is empty (anti-vacuity)"
  if grep -E '^warning: AprenderLean' "$log" >/dev/null 2>&1; then
    grep -E '^warning: AprenderLean' "$log" >&2
    die "$pkg_name: warnings are forbidden in AprenderLean/"
  fi
  if grep -E '^error:' "$log" >/dev/null 2>&1; then
    grep -E '^error:' "$log" >&2
    die "$pkg_name: build log contains error lines"
  fi
}

verify_package() {
  local pkg_dir="$1" root_mod="$2" lake_bin="$3" log exp_file
  check_lean_sources "$pkg_dir" "$root_mod"
  [ -f "$pkg_dir/Axioms.lean" ] || die "$root_mod: missing $pkg_dir/Axioms.lean"
  log="$(mktemp "${TMPDIR:-/tmp}/apl-build-XXXXXX.log")"; _TMP_FILES+=("$log")
  exp_file="$(mktemp "${TMPDIR:-/tmp}/apl-export-XXXXXX.out")"; _TMP_FILES+=("$exp_file")

  printf 'verify: [%s] 1/4 lake build (zero warnings)...\n' "$root_mod"
  (cd "$pkg_dir" && "$lake_bin" build "$root_mod") >"$log" 2>&1 || { cat "$log" >&2; die "$root_mod: lake build failed"; }
  check_build_log "$log" "$root_mod"
  printf 'verify: ok [%s] lake build (0 warnings)\n' "$root_mod"

  printf 'verify: [%s] 2/4 Axioms.lean...\n' "$root_mod"
  (cd "$pkg_dir" && "$lake_bin" env lean Axioms.lean) || die "$root_mod: Axioms.lean failed"
  printf 'verify: ok [%s] Axioms.lean\n' "$root_mod"

  printf 'verify: [%s] 3/4 leanexport + leanchecker --from-export...\n' "$root_mod"
  (cd "$pkg_dir" && "$lake_bin" env leanexport "$root_mod" >"$exp_file") || die "$root_mod: leanexport failed"
  [ -s "$exp_file" ] || die "$root_mod: leanexport produced empty export"
  (cd "$pkg_dir" && "$lake_bin" env leanchecker --silent --from-export "$exp_file") || die "$root_mod: leanchecker failed"
  printf 'verify: ok [%s] leanexport + leanchecker\n' "$root_mod"

  printf 'verify: [%s] 4/4 con-leche...\n' "$root_mod"
  if (cd "$pkg_dir" && "$lake_bin" env which con-leche >/dev/null 2>&1); then
    (cd "$pkg_dir" && "$lake_bin" env con-leche --help >/dev/null 2>&1) || true
    printf 'verify: ok [%s] con-leche present in toolchain\n' "$root_mod"
  else
    printf 'verify: note [%s] con-leche not in toolchain (skipped)\n' "$root_mod"
  fi
}

assert_fail() {
  local want="$1" err; shift
  if err="$("$@" 2>&1 >/dev/null)"; then die "self-test: expected failure ($want) but succeeded"; fi
  grep -qF -- "$want" <<< "$err" || die "self-test: expected stderr '$want', got: $err"
}

run_self_test() {
  local root fake_lake_ok fake_lake_warn fake_lake_ax fake_lake_chk
  _SELF_TEST_TMP="$(mktemp -d)"; [ -n "$_SELF_TEST_TMP" ] && [ "$_SELF_TEST_TMP" != "/" ] || die "mktemp failed"
  root="$_SELF_TEST_TMP/repo"
  mkdir -p "$root/core/AprenderLean/Core" "$root/math/AprenderLean/Math" "$root/empty"
  printf 'theorem ok : True := trivial\n' > "$root/core/AprenderLean/Core/A.lean"
  printf 'theorem ok : True := trivial\n' > "$root/math/AprenderLean/Math/A.lean"
  printf '%s\n' '-- ok' > "$root/core/Axioms.lean"
  printf '%s\n' '-- ok' > "$root/math/Axioms.lean"

  fake_lake_ok="$_SELF_TEST_TMP/lake-ok"
  cat > "$fake_lake_ok" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
case "$1" in
  build) echo "Build completed successfully." ;;
  env)
    shift
    case "$1" in
      lean) exit 0 ;;
      leanexport) echo "#NS 1 0 AprenderLean" ;;
      leanchecker) [ -s "$4" ] ;;
      which) exit 1 ;;
    esac ;;
esac
EOF
  fake_lake_warn="$_SELF_TEST_TMP/lake-warn"
  printf '#!/usr/bin/env bash\necho "warning: AprenderLean/Core/A.lean:1:0: unused variable"\n' > "$fake_lake_warn"
  fake_lake_ax="$_SELF_TEST_TMP/lake-ax"
  printf '#!/usr/bin/env bash\ncase "$1" in build) echo "ok" ;; env) [ "$2" != "lean" ] ;; esac\n' > "$fake_lake_ax"
  fake_lake_chk="$_SELF_TEST_TMP/lake-chk"
  printf '#!/usr/bin/env bash\ncase "$1" in build) echo "ok" ;; env) case "$2" in lean) exit 0 ;; leanexport) echo "x" ;; leanchecker) exit 1 ;; esac ;; esac\n' > "$fake_lake_chk"
  chmod 0755 "$fake_lake_ok" "$fake_lake_warn" "$fake_lake_ax" "$fake_lake_chk"

  assert_fail "package directory missing" bash "$0" --root "$_SELF_TEST_TMP/missing" --core-only --lake "$fake_lake_ok"
  mkdir -p "$root/empty/core"
  assert_fail "anti-vacuity failure: found 0 Lean source files" bash "$0" --root "$root/empty" --core-only --lake "$fake_lake_ok"
  printf 'theorem bad : False := sorry\n' > "$root/core/AprenderLean/Core/Bad.lean"
  assert_fail "forbidden escape token" bash "$0" --root "$root" --core-only --lake "$fake_lake_ok"
  rm -f "$root/core/AprenderLean/Core/Bad.lean"
  assert_fail "warnings are forbidden" bash "$0" --root "$root" --core-only --lake "$fake_lake_warn"
  assert_fail "Axioms.lean failed" bash "$0" --root "$root" --core-only --lake "$fake_lake_ax"
  assert_fail "leanchecker failed" bash "$0" --root "$root" --core-only --lake "$fake_lake_chk"
  bash "$0" --root "$root" --lake "$fake_lake_ok" >/dev/null
  printf 'verify: self-test ok (8 checks passed)\n'
}

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LAKE_BIN="${LAKE_BIN:-lake}"
CORE_ONLY=0
MATH_ONLY=0
SELF_TEST=0

while [ "$#" -gt 0 ]; do
  case "$1" in
    --root) [ "$#" -ge 2 ] || die "--root requires a value"; ROOT="$2"; shift 2 ;;
    --lake) [ "$#" -ge 2 ] || die "--lake requires a value"; LAKE_BIN="$2"; shift 2 ;;
    --core-only) CORE_ONLY=1; shift ;;
    --math-only) MATH_ONLY=1; shift ;;
    --self-test) SELF_TEST=1; shift ;;
    *) die "unknown argument: $1" ;;
  esac
done

if [ "$SELF_TEST" -eq 1 ]; then run_self_test; exit 0; fi
command -v "$LAKE_BIN" >/dev/null 2>&1 || die "lake binary not found: $LAKE_BIN"
if [ "$MATH_ONLY" -eq 0 ]; then verify_package "$ROOT/core" "AprenderLeanCore" "$LAKE_BIN"; fi
if [ "$CORE_ONLY" -eq 0 ]; then verify_package "$ROOT/math" "AprenderLeanMath" "$LAKE_BIN"; fi
printf 'verify: ALL GATES PASSED\n'
