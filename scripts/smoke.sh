#!/usr/bin/env bash
# Uses the `mantis` in PATH as the README describes the first minutes. Needs one backend; without any it
# checks that Mantis says so and how to get one.
#
#   scripts/smoke.sh VERSION
set -euo pipefail
version=${1:?the version that it must have}
work=$(mktemp -d "${TMPDIR:-/tmp}/mantis-smoke.XXXXXX")
trap 'rm -rf -- "${work:?}"' EXIT
export MANTIS_HOME="$work/home"
unset MANTIS_AGENT MANTIS_PROJECT
fail() {
    echo "smoke: $1" >&2
    exit 1
}
expect() {
    local wanted=$1 got=0
    shift
    "$@" >"$work/said" 2>&1 || got=$?
    [ "$got" = "$wanted" ] || { cat "$work/said"; fail "$* ended with $got, not $wanted"; }
}
[ "$(mantis --version)" = "mantis $version" ] || fail "it is $(mantis --version), not $version"
cd "$work"
expect 0 mantis init --list
expect 0 mantis schema mcp
if ! mantis doctor >"$work/doctor" 2>&1; then
    grep -q '^missing' "$work/doctor" || fail "doctor fails and names nothing"
    expect 2 mantis init demo
    grep -q 'mantis doctor' "$work/said" || fail "init does not say where to look"
    echo "smoke: no backend is installed here, and Mantis says so"
    exit 0
fi
expect 0 mantis init demo
cd demo
expect 2 mantis check
hash=$(mantis spec hash)
expect 0 mantis spec approve --hash "$hash"
expect 0 mantis check
for wrong in wrong*; do
    if mantis check "$wrong" >"$work/said" 2>&1; then fail "$wrong was accepted"; fi
done
expect 0 mantis bundle --candidate candidate -o proof.mantis
expect 3 mantis recheck proof.mantis
expect 0 mantis recheck --task-hash "$hash" proof.mantis
echo >>proof.mantis/spec/"$(ls proof.mantis/spec | head -1)"
expect 1 mantis recheck --task-hash "$hash" proof.mantis
echo "smoke: init, approve, check, bundle and recheck work"
