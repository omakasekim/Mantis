#!/usr/bin/env bash
# Everything that has to be right before a release, in one run.
#
#   scripts/gate.sh                     all parts but the package
#   scripts/gate.sh --package           also build the archive for this system, install it in a throwaway home
#                                       and use it there
#   scripts/gate.sh --only fmt,stubs    only these parts
#   scripts/gate.sh --skip tests        all but these; the summary names what was left out
#   scripts/gate.sh --need all          fail if a checker is missing (default: every one that is installed is
#                                       tested, and the summary counts what was not). all is lean,evm,verus;
#                                       aeneas needs 7 GB and has to be named: --need all,aeneas
#   scripts/gate.sh --out DIR           where the archive goes (default: dist)
#
# Parts, in this order:
#   fmt       rustfmt changes nothing
#   stubs     no unfinished code, no forbidden placeholder, no test that is switched off
#   names     no home path, user or computer name in the sources, and no file among them that git ignores
#   links     every link in the documents leads to a file or a heading that is there
#   notices   THIRD-PARTY-NOTICES.txt is up to date
#   clippy    no warning, tests included
#   tests     every test. The counts are what each program reports; one that ends without a report has failed
#   release   the program as it is shipped, and none of those names in it
#   package   with --package
#
# It stops at the first failure, says why, and ends with 1 (2: it could not start). No commit, no tag, no
# push, nothing installed outside of a throwaway folder. The logs stay in .scratch/gate/<part>.log.
#
# Env: GATE_JOBS (compilers at once, default 2), GATE_TEST_THREADS (default 2: each may start a solver).
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd -P) || exit 2
cd "$ROOT" || exit 2
LOGS="$ROOT/.scratch/gate"

cannot() {
    echo "gate: $1" >&2
    exit 2
}

ALL="fmt stubs names links notices clippy tests release package"
only="" skip="" need="" package=0 out="$ROOT/dist"
while [ $# -gt 0 ]; do
    case "$1" in
        --only | --skip | --need | --out) [ -n "${2:-}" ] || cannot "$1 needs a value" ;;
    esac
    case "$1" in
        --package) package=1; shift ;;
        --only) only=${2//,/ }; shift 2 ;;
        --skip) skip=${2//,/ }; shift 2 ;;
        --need) need=$2; shift 2 ;;
        --out) out=$2; shift 2 ;;
        -h | --help) awk 'NR > 1 { if (!/^#/) exit; sub(/^# ?/, ""); print }' "$0"; exit 0 ;;
        *) cannot "unknown argument: $1 (see --help)" ;;
    esac
done
has() { case " $1 " in *" $2 "*) return 0 ;; *) return 1 ;; esac; }
for p in $only $skip; do has "$ALL" "$p" || cannot "there is no part \"$p\" (parts: $ALL)"; done
parts="" left_out=""
for p in $ALL; do
    want=1
    if [ "$p" = package ] && [ "$package" = 0 ]; then want=0; fi
    if [ -n "$only" ]; then
        want=0
        if has "$only" "$p"; then want=1; fi
    fi
    if has "$skip" "$p"; then want=0; fi
    if [ "$want" = 1 ]; then parts="$parts $p"; else left_out="$left_out $p"; fi
done
[ -n "$parts" ] || cannot "nothing to do"

for tool in cargo git python3; do
    command -v "$tool" >/dev/null 2>&1 || cannot "$tool is not installed"
done
mkdir -p "$LOGS" || cannot "cannot write to $LOGS"
if ! mkdir "$LOGS/lock" 2>/dev/null; then
    other=$(cat "$LOGS/lock/pid" 2>/dev/null)
    if [ -n "$other" ] && kill -0 "$other" 2>/dev/null; then cannot "another gate is running (pid $other)"; fi
fi
echo $$ >"$LOGS/lock/pid" || cannot "cannot write to $LOGS"
WORK=$(mktemp -d "${TMPDIR:-/tmp}/mantis-gate.XXXXXX") || cannot "no temporary folder"
finish() {
    trap - EXIT INT TERM HUP
    rm -rf -- "${WORK:?}"
    rm -f "$LOGS/lock/pid"
    rmdir "$LOGS/lock" 2>/dev/null
}
trap finish EXIT
trap 'echo; echo "gate: stopped"; exit 130' INT TERM HUP

# Only what is set here decides what is built and tested.
for v in $(compgen -v | grep -E '^(MANTIS_(HOME|AGENT|PROJECT|REQUIRE_TOOLS|REQUIRE_AENEAS|TEST_.*)|CARGO_PROFILE_.*|RUST_TEST_.*)$'); do unset "$v"; done
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS CARGO_BUILD_RUSTFLAGS CARGO_BUILD_TARGET
export CARGO_BUILD_JOBS=${GATE_JOBS:-2} CARGO_INCREMENTAL=0 CARGO_TERM_COLOR=never GIT_OPTIONAL_LOCKS=0
export MANTIS_HOME="$WORK/home"
TARGET=${CARGO_TARGET_DIR:-$ROOT/target}

version=$(sed -n 's/^version = "\(.*\)"/\1/p' Cargo.toml | head -1)
[ -n "$version" ] || cannot "Cargo.toml has no version"
cargo metadata --locked --format-version 1 >/dev/null 2>"$WORK/metadata" \
    || cannot "Cargo.lock does not fit Cargo.toml, or crates are missing: $(grep -m1 '^error' "$WORK/metadata")"

say() { printf '%s\n' "$*" >"$WORK/said"; }
first() { LC_ALL=C grep -a -m1 -E -- "$1" "$LOGS/$PART.log"; }
last() { tail -1 "$LOGS/$PART.log"; }

part_fmt() {
    cargo fmt --all --check && { say "clean"; return 0; }
    say "not formatted: cargo fmt --all"
    return 1
}
scan() { python3 -I scripts/gate-scan.py "$@"; }
part_stubs() { scan stubs; local rc=$?; say "$(if [ $rc = 0 ]; then last; else head -1 "$LOGS/$PART.log"; fi)"; return $rc; }
part_names() { scan names; local rc=$?; say "$(if [ $rc = 0 ]; then last; else head -1 "$LOGS/$PART.log"; fi)"; return $rc; }
part_links() { scan links; local rc=$?; say "$(if [ $rc = 0 ]; then last; else head -1 "$LOGS/$PART.log"; fi)"; return $rc; }
part_notices() {
    scripts/gen-notices.py --check && { say "up to date"; return 0; }
    say "THIRD-PARTY-NOTICES.txt is out of date, or a licence is missing (scripts/gen-notices.py)"
    return 1
}
part_clippy() {
    nice cargo clippy --locked --workspace --all-targets -- -D warnings && { say "no warnings"; return 0; }
    say "$(first '^error')"
    return 1
}
part_tests() {
    local rc
    case ",$need," in *,all,*) need="$need,lean,evm,verus"; export MANTIS_REQUIRE_TOOLS=1 ;; esac
    case ",$need," in *,aeneas,*) export MANTIS_REQUIRE_AENEAS=1 ;; esac
    MANTIS_TEST_NEED="$need" nice cargo test --locked --workspace --no-fail-fast -- --show-output \
        --test-threads="${GATE_TEST_THREADS:-2}" && rc=0 || rc=$?
    scan tests "$LOGS/tests.log" "$rc" >"$WORK/tests" && rc=0 || rc=1
    cat "$WORK/tests"
    say "$(tail -1 "$WORK/tests")"
    return $rc
}
part_release() {
    RUSTFLAGS="--remap-path-prefix=$ROOT=. --remap-path-prefix=$HOME=~" \
        nice cargo build --locked --release -p mantis --target-dir "$TARGET/ship" || { say "$(first '^error')"; return 1; }
    scan names "$TARGET/ship/release/mantis" || { say "$(last)"; return 1; }
    say "mantis $version, $(($(wc -c <"$TARGET/ship/release/mantis") / 1024)) KiB"
}
part_package() {
    local names=",$need,"
    names=${names/,all,/,lean,evm,verus,}
    scripts/package.sh --out "$out" ${need:+--need "$names"} || { say "$(last)"; return 1; }
    say "$(last)"
}

commit=$(git rev-parse --short HEAD) || cannot "this is not a git repository"
changed=$(git status --porcelain | grep -c '')
echo "Mantis $version, $commit$([ "$changed" = 0 ] || echo " and $changed changed files")"
begun=$SECONDS tested=""
for PART in $parts; do
    at=$SECONDS
    say "it ended without a reason"
    # Without a terminal, so that nothing waits for an answer.
    if "part_$PART" >"$LOGS/$PART.log" 2>&1 </dev/null; then
        printf 'ok    %-8s %5d s   %s\n' "$PART" $((SECONDS - at)) "$(cat "$WORK/said")"
        if [ "$PART" = tests ]; then tested=" Tests: $(cat "$WORK/said")."; fi
    else
        printf 'FAIL  %-8s %5d s   %s\n\n' "$PART" $((SECONDS - at)) "$(cat "$WORK/said")"
        echo "The end of $LOGS/$PART.log:"
        tail -20 "$LOGS/$PART.log" | cut -c1-240 | sed 's/^/    /'
        echo
        echo "GATE FAILED after $((SECONDS - begun)) s."
        exit 1
    fi
done
echo
if [ -n "$left_out" ]; then
    echo "PASSED in $((SECONDS - begun)) s, without:$left_out.$tested"
else
    echo "GATE PASSED in $((SECONDS - begun)) s.$tested"
fi
