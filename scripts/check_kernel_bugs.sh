#!/usr/bin/env bash
# Sovereign negative-bug counterexample verifier for AprenderLeanCore.Kernel.
# Enforces:
#   1. >=45 GPU sync-bug pairs, >=10 calibration probes, >=15 CPU SIMD/Rayon/Quant/WGSL/Metal pairs (>=60 total)
#   2. Zero escape/trust tokens in NegativeBugs/*.lean and 100% pinning in core/Axioms.lean
#   3. Live Lean 4 compiler falsification: buggy kernels MUST fail elaboration, fixed pairs MUST pass
#   4. --self-test: planted-mutant failure assertions on every gate above
set -euo pipefail

die() { printf 'check_kernel_bugs: error: %s\n' "$*" >&2; exit 1; }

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

run_negative_probe() {
  local root="$1" lake_bin="$2" name="$3" buggy_src="$4" fixed_src="$5"
  local out_file
  out_file="$(mktemp "${TMPDIR:-/tmp}/apl-kbug-XXXXXX.log")"; _TMP_FILES+=("$out_file")

  if printf '%s\n' "$buggy_src" | run_in_dir "$root" "$lake_bin" env lean --stdin >"$out_file" 2>&1; then
    die "probe [$name]: buggy kernel unexpectedly accepted by Lean"
  fi
  if ! printf '%s\n' "$fixed_src" | run_in_dir "$root" "$lake_bin" env lean --stdin >"$out_file" 2>&1; then
    cat -- "$out_file" >&2
    die "probe [$name]: fixed pair failed Lean check"
  fi
}

has_exact_axiom_pin() {
  local want="$1" axioms_file="$2"
  WANT="$want" awk '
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

check_kernel_bugs() {
  local root="$1" lake_bin="$2"
  local bug_dir="$root/core/AprenderLeanCore/Kernel/NegativeBugs"
  local axioms_file="$root/core/Axioms.lean"
  local gpu_file="$bug_dir/GpuSyncBugs.lean"
  local cal_file="$bug_dir/CalibrationProbes.lean"
  local cpu_file="$bug_dir/CpuSimdQuantBugs.lean"
  local gpu_n cal_n cpu_n total_n f thm pinned_n=0
  local buggy_src fixed_src

  if [[ ! -d "$bug_dir" ]]; then die "missing NegativeBugs directory: $bug_dir"; fi
  if [[ ! -f "$axioms_file" ]]; then die "missing core/Axioms.lean: $axioms_file"; fi
  for f in "$gpu_file" "$cal_file" "$cpu_file"; do
    if [[ ! -f "$f" ]]; then die "missing required NegativeBugs file: $f"; fi
    if grep -nE '(^|[^A-Za-z0-9_])(sorry|admit|sorryAx|native_decide|ofReduceBool|trustCompiler|unsafe|implemented_by|extern)([^A-Za-z0-9_]|$)' -- "$f" | grep -vE '^[0-9]+:[[:space:]]*--' >/dev/null 2>&1; then
      die "forbidden escape/trust token in $f"
    fi
  done

  gpu_n="$(grep -cE '^theorem[[:space:]]+[A-Za-z0-9_.]' -- "$gpu_file" || true)"
  cal_n="$(grep -cE '^theorem[[:space:]]+[A-Za-z0-9_.]' -- "$cal_file" || true)"
  cpu_n="$(grep -cE '^theorem[[:space:]]+[A-Za-z0-9_.]' -- "$cpu_file" || true)"
  total_n=$((gpu_n + cal_n + cpu_n))

  if [[ "$gpu_n" -lt 45 ]]; then die "below GPU sync-bug budget: found $gpu_n (< 45)"; fi
  if [[ "$cal_n" -lt 10 ]]; then die "below calibration probe budget: found $cal_n (< 10)"; fi
  if [[ "$cpu_n" -lt 15 ]]; then die "below CPU SIMD/Quant bug budget: found $cpu_n (< 15)"; fi
  if [[ "$total_n" -lt 60 ]]; then die "below total negative-bug budget: found $total_n (< 60)"; fi

  while IFS= read -r thm; do
    if [[ -z "$thm" ]]; then continue; fi
    pinned_n=$((pinned_n + 1))
    if ! has_exact_axiom_pin "AprenderLean.Core.Kernel.${thm}" "$axioms_file"; then
      die "unpinned negative-bug theorem (missing from core/Axioms.lean): $thm"
    fi
  done < <(grep -hE '^theorem[[:space:]]+[A-Za-z0-9_.]' -- "$gpu_file" "$cal_file" "$cpu_file" | awk '{print $2}')

  if [[ "$pinned_n" -lt 60 ]]; then
    die "anti-vacuity failure: only $pinned_n pinned negative-bug theorems"
  fi

  # Live Lean 4 compiler falsification: 6 buggy-FAIL / fixed-PASS pairs across all categories
  buggy_src=$'import AprenderLeanCore.Kernel.Proofs.VCBridge\nopen AprenderLean.Core.Kernel\ntheorem _neg_gpu_bar : UniformBarriers [.branch false [.barrier .barSync] []] := by\n  exact stepCfgOps_sound_UniformBarriers (st := SyncState.init) (st\' := SyncState.init) rfl'
  fixed_src=$'import AprenderLeanCore.Kernel.Proofs.VCBridge\nopen AprenderLean.Core.Kernel\ntheorem _pos_gpu_bar : UniformBarriers [.branch true [.barrier .barSync] []] := by\n  exact stepCfgOps_sound_UniformBarriers (st := SyncState.init) (st\' := SyncState.init) rfl'
  run_negative_probe "$root" "$lake_bin" "gpu-divergent-barrier" "$buggy_src" "$fixed_src"

  buggy_src=$'import AprenderLeanCore.Kernel.Proofs.VCBridge\nopen AprenderLean.Core.Kernel\ntheorem _neg_tmem_uaf : TmemLifecycle [.alloc, .dealloc, .load] := rfl'
  fixed_src=$'import AprenderLeanCore.Kernel.Proofs.VCBridge\nopen AprenderLean.Core.Kernel\ntheorem _pos_tmem_ok : TmemLifecycle [.alloc, .load, .dealloc] := rfl'
  run_negative_probe "$root" "$lake_bin" "tmem-uaf" "$buggy_src" "$fixed_src"

  buggy_src=$'import AprenderLeanCore.Kernel.Proofs.VCBridge\nopen AprenderLean.Core.Kernel\ntheorem _neg_global_oob : KernelNoOobGlobal [⟨96, 64⟩] 128 := spansWithinCheck_sound (by decide)'
  fixed_src=$'import AprenderLeanCore.Kernel.Proofs.VCBridge\nopen AprenderLean.Core.Kernel\ntheorem _pos_global_ok : KernelNoOobGlobal [⟨64, 64⟩] 128 := spansWithinCheck_sound (by decide)'
  run_negative_probe "$root" "$lake_bin" "global-oob" "$buggy_src" "$fixed_src"

  buggy_src=$'import AprenderLeanCore.Kernel.Proofs.VCBridge\nopen AprenderLean.Core.Kernel\ntheorem _neg_cal_rank : KernelNoOobClusterRank [0, 8] 8 := vc_cluster_rank_no_oob (by decide)'
  fixed_src=$'import AprenderLeanCore.Kernel.Proofs.VCBridge\nopen AprenderLean.Core.Kernel\ntheorem _pos_cal_rank : KernelNoOobClusterRank [0, 7] 8 := vc_cluster_rank_no_oob (by decide)'
  run_negative_probe "$root" "$lake_bin" "cal-cluster-rank" "$buggy_src" "$fixed_src"

  buggy_src=$'import AprenderLeanCore.Kernel.Proofs.VCBridge\nopen AprenderLean.Core.Kernel\ntheorem _neg_simd_tail : SimdTailCoverage (13 / 8) 8 13 := by apl_kernel_vc'
  fixed_src=$'import AprenderLeanCore.Kernel.Proofs.VCBridge\nopen AprenderLean.Core.Kernel\ntheorem _pos_simd_tail : SimdTailCoverage (AprenderLean.Core.ceilDiv 13 8) 8 13 := by apl_kernel_vc'
  run_negative_probe "$root" "$lake_bin" "cpu-simd-tail" "$buggy_src" "$fixed_src"

  buggy_src=$'import AprenderLeanCore.Kernel.Proofs.VCBridge\nopen AprenderLean.Core.Kernel\ntheorem _neg_q4k_buf : QuantBlockBounds .q4_k 257 144 := QuantBlockBounds_of_padded .q4_k (by decide)'
  fixed_src=$'import AprenderLeanCore.Kernel.Proofs.VCBridge\nopen AprenderLean.Core.Kernel\ntheorem _pos_q4k_buf : QuantBlockBounds .q4_k 257 288 := QuantBlockBounds_of_padded .q4_k (by decide)'
  run_negative_probe "$root" "$lake_bin" "q4k-undersized-buf" "$buggy_src" "$fixed_src"

  printf 'check_kernel_bugs: ok (%d GPU + %d calibration + %d CPU/SIMD/Quant = %d paired theorems pinned, 6/6 live Lean negative/positive probes PASS)\n' \
    "$gpu_n" "$cal_n" "$cpu_n" "$total_n"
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
  PASS_COUNT=0
  local root bug_dir fake_ok fake_accept_bug fake_reject_fix i
  _SELF_TEST_TMP="$(mktemp -d)"
  if [[ -z "$_SELF_TEST_TMP" || "$_SELF_TEST_TMP" == "/" ]]; then die "mktemp failed"; fi
  root="$_SELF_TEST_TMP/repo"
  bug_dir="$root/core/AprenderLeanCore/Kernel/NegativeBugs"
  mkdir -p "$bug_dir"

  printf 'apl_axioms_subset\n' > "$root/core/Axioms.lean"
  : > "$bug_dir/GpuSyncBugs.lean"
  for i in $(seq 1 45); do
    printf 'theorem g_%d : True := trivial\n' "$i" >> "$bug_dir/GpuSyncBugs.lean"
    printf '  AprenderLean.Core.Kernel.g_%d\n' "$i" >> "$root/core/Axioms.lean"
  done
  : > "$bug_dir/CalibrationProbes.lean"
  for i in $(seq 1 10); do
    printf 'theorem c_%d : True := trivial\n' "$i" >> "$bug_dir/CalibrationProbes.lean"
    printf '  AprenderLean.Core.Kernel.c_%d\n' "$i" >> "$root/core/Axioms.lean"
  done
  : > "$bug_dir/CpuSimdQuantBugs.lean"
  for i in $(seq 1 15); do
    printf 'theorem s_%d : True := trivial\n' "$i" >> "$bug_dir/CpuSimdQuantBugs.lean"
    printf '  AprenderLean.Core.Kernel.s_%d\n' "$i" >> "$root/core/Axioms.lean"
  done

  fake_ok="$_SELF_TEST_TMP/lake-ok"
  cat > "$fake_ok" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
src="$(cat)"
if grep -qF -- 'theorem _neg_' <<< "$src"; then exit 1; fi
exit 0
EOF
  fake_accept_bug="$_SELF_TEST_TMP/lake-accept-bug"
  printf '#!/usr/bin/env bash\ncat >/dev/null\nexit 0\n' > "$fake_accept_bug"
  fake_reject_fix="$_SELF_TEST_TMP/lake-reject-fix"
  printf '#!/usr/bin/env bash\ncat >/dev/null\nexit 1\n' > "$fake_reject_fix"
  chmod 0755 "$fake_ok" "$fake_accept_bug" "$fake_reject_fix"

  assert_fail "missing NegativeBugs directory" bash "$0" --root "$_SELF_TEST_TMP/missing" --lake "$fake_ok"

  cp -- "$bug_dir/GpuSyncBugs.lean" "$_SELF_TEST_TMP/gpu.bak"
  printf 'theorem g_1 : True := trivial\n' > "$bug_dir/GpuSyncBugs.lean"
  assert_fail "below GPU sync-bug budget" bash "$0" --root "$root" --lake "$fake_ok"
  cp -- "$_SELF_TEST_TMP/gpu.bak" "$bug_dir/GpuSyncBugs.lean"

  cp -- "$bug_dir/CalibrationProbes.lean" "$_SELF_TEST_TMP/cal.bak"
  printf 'theorem c_1 : True := trivial\n' > "$bug_dir/CalibrationProbes.lean"
  assert_fail "below calibration probe budget" bash "$0" --root "$root" --lake "$fake_ok"
  cp -- "$_SELF_TEST_TMP/cal.bak" "$bug_dir/CalibrationProbes.lean"

  cp -- "$bug_dir/CpuSimdQuantBugs.lean" "$_SELF_TEST_TMP/cpu.bak"
  printf 'theorem s_1 : True := trivial\n' > "$bug_dir/CpuSimdQuantBugs.lean"
  assert_fail "below CPU SIMD/Quant bug budget" bash "$0" --root "$root" --lake "$fake_ok"
  cp -- "$_SELF_TEST_TMP/cpu.bak" "$bug_dir/CpuSimdQuantBugs.lean"

  printf 'theorem unpinned_bug : True := trivial\n' >> "$bug_dir/GpuSyncBugs.lean"
  assert_fail "unpinned negative-bug theorem" bash "$0" --root "$root" --lake "$fake_ok"
  cp -- "$root/core/Axioms.lean" "$_SELF_TEST_TMP/axioms.bak"
  printf '  -- AprenderLean.Core.Kernel.unpinned_bug\n' >> "$root/core/Axioms.lean"
  assert_fail "unpinned negative-bug theorem" bash "$0" --root "$root" --lake "$fake_ok"
  cp -- "$_SELF_TEST_TMP/axioms.bak" "$root/core/Axioms.lean"
  cp -- "$_SELF_TEST_TMP/gpu.bak" "$bug_dir/GpuSyncBugs.lean"

  printf 'theorem esc_bug : False := sorry\n' >> "$bug_dir/GpuSyncBugs.lean"
  assert_fail "forbidden escape/trust token" bash "$0" --root "$root" --lake "$fake_ok"
  cp -- "$_SELF_TEST_TMP/gpu.bak" "$bug_dir/GpuSyncBugs.lean"

  assert_fail "buggy kernel unexpectedly accepted" bash "$0" --root "$root" --lake "$fake_accept_bug"
  assert_fail "fixed pair failed Lean check" bash "$0" --root "$root" --lake "$fake_reject_fix"

  bash "$0" --root "$root" --lake "$fake_ok" >/dev/null
  PASS_COUNT=$((PASS_COUNT + 1))
  printf 'check_kernel_bugs: self-test ok (%d checks passed)\n' "$PASS_COUNT"
}

SCRIPT_DIR="$(dirname -- "${BASH_SOURCE[0]}")"
ROOT="$(run_in_dir "$SCRIPT_DIR/.." pwd)"
LAKE_BIN="${LAKE_BIN:-lake}"
SELF_TEST=0

while [[ "$#" -gt 0 ]]; do
  case "$1" in
    --root) if [[ "$#" -lt 2 ]]; then die "--root requires a value"; fi; ROOT="$2"; shift 2 ;;
    --lake) if [[ "$#" -lt 2 ]]; then die "--lake requires a value"; fi; LAKE_BIN="$2"; shift 2 ;;
    --self-test) SELF_TEST=1; shift ;;
    *) die "unknown argument: $1" ;;
  esac
done

if [[ "$SELF_TEST" -eq 1 ]]; then run_self_test; exit 0; fi
if ! command -v "$LAKE_BIN" >/dev/null 2>&1; then die "lake binary not found: $LAKE_BIN"; fi
check_kernel_bugs "$ROOT" "$LAKE_BIN"
