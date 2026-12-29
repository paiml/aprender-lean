#!/usr/bin/env bash
# Mechanical falsification gate for README.md and docs/hero.svg in aprender-lean.
# Every numeric claim, toolchain pin, module name, theorem/macro count, Lake
# package name, and local markdown link is checked against the live repository.
set -euo pipefail

die() { printf 'verify_readme: error: %s\n' "$*" >&2; exit 1; }

_SELF_TEST_TMP=""
cleanup() {
  local stmp
  stmp="${_SELF_TEST_TMP:-}"
  _SELF_TEST_TMP=""
  if [[ -n "$stmp" && "$stmp" != "/" ]]; then rm -rf -- "${stmp:?}"; fi
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

verify_readme() {
  local root="$1"
  local readme="$root/README.md"
  local hero="$root/docs/hero.svg"
  local site="$root/docs/index.html"
  local tc_root="$root/lean-toolchain"
  local tc_math="$root/math/lean-toolchain"
  local tc_docs="$root/docbuild/lean-toolchain"
  local tc_qs="$root/examples/quickstart/lean-toolchain"

  if [[ ! -f "$readme" ]]; then die "missing README.md at $readme"; fi
  if [[ ! -f "$hero" ]]; then die "missing hero SVG at $hero"; fi
  if [[ ! -f "$site" ]]; then die "missing Pages landing page at $site"; fi
  if [[ ! -f "$tc_root" || ! -f "$tc_math" || ! -f "$tc_docs" || ! -f "$tc_qs" ]]; then
    die "missing lean-toolchain files (need root, math/, docbuild/, examples/quickstart/)"
  fi

  # 1. Toolchain version parity across root, math/, docbuild/, examples/quickstart/, README.md, docs/hero.svg, docs/index.html
  local root_tc math_tc docs_tc qs_tc tc_ver
  root_tc="$(tr -d '[:space:]' < "$tc_root")"
  math_tc="$(tr -d '[:space:]' < "$tc_math")"
  docs_tc="$(tr -d '[:space:]' < "$tc_docs")"
  qs_tc="$(tr -d '[:space:]' < "$tc_qs")"
  if [[ "$root_tc" != "$math_tc" ]]; then
    die "toolchain mismatch between root ($root_tc) and math ($math_tc)"
  fi
  if [[ "$root_tc" != "$docs_tc" ]]; then
    die "toolchain mismatch between root ($root_tc) and docbuild ($docs_tc)"
  fi
  if [[ "$root_tc" != "$qs_tc" ]]; then
    die "toolchain mismatch between root ($root_tc) and quickstart ($qs_tc)"
  fi
  tc_ver="${root_tc##*:}"
  if [[ -z "$tc_ver" ]]; then die "empty toolchain version in $tc_root"; fi
  if ! grep -qF -- "$tc_ver" "$readme"; then
    die "README.md does not cite live toolchain version $tc_ver"
  fi
  if ! grep -qF -- "$tc_ver" "$hero"; then
    die "docs/hero.svg does not cite live toolchain version $tc_ver"
  fi
  if ! grep -qF -- "$tc_ver" "$site"; then
    die "docs/index.html does not cite live toolchain version $tc_ver"
  fi

  # 2. Exact module, theorem, and macro counts
  local core_mods math_mods total_mods core_thms math_thms total_thms core_macros math_macros total_macros
  core_mods="$(find "$root/core/AprenderLeanCore" -type f -name '*.lean' 2>/dev/null | wc -l | tr -d ' ')"
  math_mods="$(find "$root/math/AprenderLeanMath" -type f -name '*.lean' 2>/dev/null | wc -l | tr -d ' ')"
  total_mods=$((core_mods + math_mods))
  if [[ "$total_mods" -eq 0 ]]; then die "anti-vacuity failure: 0 Lean modules found"; fi

  core_thms="$( (find "$root/core/AprenderLeanCore" -type f -name '*.lean' -exec grep -hE '^theorem[[:space:]]+' {} + 2>/dev/null || true) | wc -l | tr -d ' ')"
  math_thms="$( (find "$root/math/AprenderLeanMath" -type f -name '*.lean' -exec grep -hE '^theorem[[:space:]]+' {} + 2>/dev/null || true) | wc -l | tr -d ' ')"
  total_thms=$((core_thms + math_thms))
  if [[ "$total_thms" -eq 0 ]]; then die "anti-vacuity failure: 0 theorems found"; fi

  core_macros="$( (find "$root/core/AprenderLeanCore" -type f -name '*.lean' -exec grep -hE '^macro[[:space:]]+"' {} + 2>/dev/null || true) | wc -l | tr -d ' ')"
  math_macros="$( (find "$root/math/AprenderLeanMath" -type f -name '*.lean' -exec grep -hE '^macro[[:space:]]+"' {} + 2>/dev/null || true) | wc -l | tr -d ' ')"
  total_macros=$((core_macros + math_macros))

  if ! grep -qE -- "(^|[^0-9])${total_thms} theorems" "$hero"; then
    die "docs/hero.svg theorem count mismatch (expected '${total_thms} theorems')"
  fi
  if ! grep -qE -- "(^|[^0-9])${total_mods} modules" "$hero"; then
    die "docs/hero.svg module count mismatch (expected '${total_mods} modules')"
  fi
  if ! grep -qE -- "(^|[^0-9])${total_macros} tactic macros" "$hero"; then
    die "docs/hero.svg macro count mismatch (expected '${total_macros} tactic macros')"
  fi
  if ! grep -qE -- "(^|[^0-9])${total_thms} theorems" "$site"; then
    die "docs/index.html theorem count mismatch (expected '${total_thms} theorems')"
  fi
  if ! grep -qE -- "(^|[^0-9])${total_mods} modules" "$site"; then
    die "docs/index.html module count mismatch (expected '${total_mods} modules')"
  fi
  if ! grep -qE -- "(^|[^0-9])${total_macros} tactic macros" "$site"; then
    die "docs/index.html macro count mismatch (expected '${total_macros} tactic macros')"
  fi
  if grep -qiE '<script|\bon[a-z]+[[:space:]]*=|javascript:|<iframe|<object|<embed' "$site"; then
    die "docs/index.html must remain zero-JS (found active script/handler/embed)"
  fi
  for want_site in 'src="hero.svg"' 'href="docs/"' 'href="docs/AprenderLeanCore.html"' 'href="docs/AprenderLeanMath.html"' '0 sorry' '0 warnings' '100% axiom coverage' 'name = "aprender-lean"' 'name = "aprender-lean-math"'; do
    if ! grep -qF -- "$want_site" "$site"; then
      die "docs/index.html missing expected verified claim/link: $want_site"
    fi
  done
  if ! grep -qF -- "| **${total_mods}** | **${total_thms}** | **${total_macros}** |" "$readme"; then
    die "README.md architecture totals mismatch (expected ${total_mods} modules, ${total_thms} theorems, ${total_macros} macros)"
  fi
  if ! grep -qF -- "(${total_thms}/${total_thms})" "$readme"; then
    die "README.md 100% theorem coverage claim mismatch (expected (${total_thms}/${total_thms}))"
  fi
  if ! grep -qF -- "(${total_macros}/${total_macros})" "$readme"; then
    die "README.md 100% macro coverage claim mismatch (expected (${total_macros}/${total_macros}))"
  fi

  # 3. Every live module file appears in README.md with its exact theorem count
  local f rel mod_thms
  while IFS= read -r f; do
    rel="${f#"$root"/}"
    mod_thms="$(grep -cE '^theorem[[:space:]]+' -- "$f" || true)"
    if ! grep -qF -- "($rel) | ${mod_thms} |" "$readme"; then
      die "README.md module inventory missing or wrong theorem count for $rel (expected $mod_thms)"
    fi
  done < <(find "$root/core/AprenderLeanCore" "$root/math/AprenderLeanMath" -type f -name '*.lean' | sort)

  # 4. Every local markdown link (inline, empty-alt image, nested badge, reference def) resolves to an existing file
  local link link_count=0
  while IFS= read -r link; do
    if [[ -z "$link" ]]; then continue; fi
    link_count=$((link_count + 1))
    if [[ ! -e "$root/$link" ]]; then
      die "broken local link in README.md: $link"
    fi
  done < <(
    awk '
      /^```/ { in_code = !in_code; next }
      in_code { next }
      /^[[:space:]]*\[[^]]+\]:[[:space:]]*/ {
        line = $0
        sub(/^[[:space:]]*\[[^]]+\]:[[:space:]]*/, "", line)
        sub(/[[:space:]].*$/, "", line)
        gsub(/^<|>$/, "", line)
        if (line != "") print line
        next
      }
      {
        s = $0
        n = length(s)
        for (i = 1; i <= n; i++) {
          if (substr(s, i, 2) == "](") {
            j = i + 2
            depth = 1
            while (j <= n && depth > 0) {
              c = substr(s, j, 1)
              if (c == "(") depth++
              else if (c == ")") depth--
              j++
            }
            if (depth == 0) {
              url = substr(s, i + 2, j - i - 3)
              sub(/[[:space:]].*$/, "", url)
              gsub(/^<|>$/, "", url)
              if (url != "") print url
            }
          }
        }
      }
    ' "$readme" | grep -vE '^(https?://|#)' | sed 's/#.*$//' | sort -u
  )
  if [[ "$link_count" -eq 0 ]]; then die "anti-vacuity failure: 0 local links found in README.md"; fi

  # 5. Lake package names match lakefile.toml
  if ! grep -qF -- 'name = "aprender-lean"' "$readme"; then
    die "README.md missing Lake package name aprender-lean"
  fi
  if ! grep -qF -- 'name = "aprender-lean-math"' "$readme"; then
    die "README.md missing Lake package name aprender-lean-math"
  fi

  printf 'verify_readme: ok (%d modules, %d theorems, %d macros, %d local links, toolchain=%s)\n' \
    "$total_mods" "$total_thms" "$total_macros" "$link_count" "$tc_ver"
}

assert_fail() {
  local want="$1" err
  shift
  if err="$("$@" 2>&1 >/dev/null)"; then
    die "self-test: expected failure ($want) but succeeded"
  fi
  if ! grep -qF -- "$want" <<< "$err"; then
    die "self-test: expected stderr '$want', got: $err"
  fi
}

run_self_test() {
  local base work
  _SELF_TEST_TMP="$(mktemp -d)"
  if [[ -z "$_SELF_TEST_TMP" || "$_SELF_TEST_TMP" == "/" ]]; then die "mktemp failed"; fi
  base="$_SELF_TEST_TMP/good"
  mkdir -p "$base/core/AprenderLeanCore" "$base/math/AprenderLeanMath" "$base/docs" "$base/docbuild" "$base/examples/quickstart"
  printf 'leanprover/lean4:v4.38.0-rc2\n' > "$base/lean-toolchain"
  printf 'leanprover/lean4:v4.38.0-rc2\n' > "$base/math/lean-toolchain"
  printf 'leanprover/lean4:v4.38.0-rc2\n' > "$base/docbuild/lean-toolchain"
  printf 'leanprover/lean4:v4.38.0-rc2\n' > "$base/examples/quickstart/lean-toolchain"
  printf 'theorem t1 : True := trivial\nmacro "m1" : tactic => `(tactic| trivial)\n' > "$base/core/AprenderLeanCore/A.lean"
  printf 'theorem t2 : True := trivial\n' > "$base/math/AprenderLeanMath/B.lean"
  printf '<svg>v4.38.0-rc2 2 modules 2 theorems 1 tactic macros</svg>\n' > "$base/docs/hero.svg"
  printf '<html><img src="hero.svg"><a href="docs/"></a><a href="docs/AprenderLeanCore.html"></a><a href="docs/AprenderLeanMath.html"></a>v4.38.0-rc2 2 modules 2 theorems 1 tactic macros 0 sorry 0 warnings 100%% axiom coverage name = "aprender-lean" name = "aprender-lean-math"</html>\n' > "$base/docs/index.html"
  cat > "$base/README.md" <<'EOF'
# test
v4.38.0-rc2
![hero](docs/hero.svg)
| **2** | **2** | **1** |
| [A](core/AprenderLeanCore/A.lean) | 1 | ok |
| [B](math/AprenderLeanMath/B.lean) | 1 | ok |
(2/2) (1/1)
name = "aprender-lean"
name = "aprender-lean-math"
EOF

  # Baseline passes
  bash "$0" --root "$base" >/dev/null

  # Mutant 1: stale toolchain in README
  work="$_SELF_TEST_TMP/m1"; cp -a "$base" "$work"
  sed -i 's/v4\.38\.0-rc2/v4.29.0-rc4/g' "$work/README.md"
  assert_fail "does not cite live toolchain version" bash "$0" --root "$work"

  # Mutant 2: wrong theorem count in hero.svg
  work="$_SELF_TEST_TMP/m2"; cp -a "$base" "$work"
  sed -i 's/2 theorems/99 theorems/' "$work/docs/hero.svg"
  assert_fail "hero.svg theorem count mismatch" bash "$0" --root "$work"

  # Mutant 3: wrong totals row in README
  work="$_SELF_TEST_TMP/m3"; cp -a "$base" "$work"
  sed -i 's/| \*\*2\*\* | \*\*2\*\* | \*\*1\*\* |/| **2** | **99** | **1** |/' "$work/README.md"
  assert_fail "architecture totals mismatch" bash "$0" --root "$work"

  # Mutant 4: missing module in README inventory
  work="$_SELF_TEST_TMP/m4"; cp -a "$base" "$work"
  sed -i '/AprenderLeanMath\/B\.lean/d' "$work/README.md"
  assert_fail "module inventory missing" bash "$0" --root "$work"

  # Mutant 5: broken local link in README
  work="$_SELF_TEST_TMP/m5"; cp -a "$base" "$work"
  printf '[broken](does/not/exist.md)\n' >> "$work/README.md"
  assert_fail "broken local link" bash "$0" --root "$work"

  # Mutant 6: missing Lake package name
  work="$_SELF_TEST_TMP/m6"; cp -a "$base" "$work"
  sed -i '/aprender-lean-math/d' "$work/README.md"
  assert_fail "missing Lake package name" bash "$0" --root "$work"

  # Mutant 7: broken nested badge target link
  work="$_SELF_TEST_TMP/m7"; cp -a "$base" "$work"
  printf '[![Version](https://img.shields.io/badge/v-1-blue)](does/not/exist.toml)\n' >> "$work/README.md"
  assert_fail "broken local link" bash "$0" --root "$work"

  # Mutant 8: broken empty-alt image link
  work="$_SELF_TEST_TMP/m8"; cp -a "$base" "$work"
  printf '![](does/not/exist.svg)\n' >> "$work/README.md"
  assert_fail "broken local link" bash "$0" --root "$work"

  # Mutant 9: broken nested badge with brackets in alt text
  work="$_SELF_TEST_TMP/m9"; cp -a "$base" "$work"
  printf '[![Build [CI]](https://img.shields.io/badge/ci-ok-green)](does/not/exist.yml)\n' >> "$work/README.md"
  assert_fail "broken local link" bash "$0" --root "$work"

  # Mutant 10: broken reference-style link definition
  work="$_SELF_TEST_TMP/m10"; cp -a "$base" "$work"
  printf '[ref-doc]: does/not/exist.md\n' >> "$work/README.md"
  assert_fail "broken local link" bash "$0" --root "$work"

  # Mutant 11: stale theorem count in docs/index.html
  work="$_SELF_TEST_TMP/m11"; cp -a "$base" "$work"
  sed -i 's/2 theorems/99 theorems/' "$work/docs/index.html"
  assert_fail "docs/index.html theorem count mismatch" bash "$0" --root "$work"

  # Mutant 12: forbidden <script> tag in docs/index.html
  work="$_SELF_TEST_TMP/m12"; cp -a "$base" "$work"
  printf '<script>alert(1)</script>\n' >> "$work/docs/index.html"
  assert_fail "docs/index.html must remain zero-JS" bash "$0" --root "$work"

  # Mutant 13: mismatched docbuild/lean-toolchain
  work="$_SELF_TEST_TMP/m13"; cp -a "$base" "$work"
  printf 'leanprover/lean4:v4.29.0-rc4\n' > "$work/docbuild/lean-toolchain"
  assert_fail "toolchain mismatch between root" bash "$0" --root "$work"

  # Mutant 14: inline event handler in docs/index.html
  work="$_SELF_TEST_TMP/m14"; cp -a "$base" "$work"
  printf '<img src="hero.svg" onerror="alert(1)">\n' >> "$work/docs/index.html"
  assert_fail "docs/index.html must remain zero-JS" bash "$0" --root "$work"

  # Mutant 15: missing docbuild/lean-toolchain (anti-vacuity)
  work="$_SELF_TEST_TMP/m15"; cp -a "$base" "$work"
  rm -f -- "$work/docbuild/lean-toolchain"
  assert_fail "missing lean-toolchain files" bash "$0" --root "$work"

  # Mutant 16: mismatched examples/quickstart/lean-toolchain
  work="$_SELF_TEST_TMP/m16"; cp -a "$base" "$work"
  printf 'leanprover/lean4:v4.29.0-rc4\n' > "$work/examples/quickstart/lean-toolchain"
  assert_fail "toolchain mismatch between root" bash "$0" --root "$work"

  printf 'verify_readme: self-test ok (17 checks passed)\n'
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
verify_readme "$ROOT"
