#!/usr/bin/env bash
# Uses the `mantis` in PATH as the README describes the first minutes, once with each backend that is
# installed. Without any it checks that Mantis says so and how to get one.
#
#   scripts/smoke.sh VERSION [BACKEND...]    these backends have to be there, and a sandbox for them
set -euo pipefail
version=${1:?the version that it must have}
shift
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
doctor=0
mantis doctor >"$work/doctor" 2>&1 || doctor=$?
here=$(sed -n 's/^ok  *backend \([a-z]*\) .*/\1/p' "$work/doctor")
for needed in "$@"; do
    grep -qx "$needed" <<<"$here" || { cat "$work/doctor"; fail "the backend $needed is missing"; }
done
if [ "$doctor" != 0 ]; then
    grep -q '^missing' "$work/doctor" || fail "doctor fails and names nothing"
    expect 2 mantis init demo
    grep -q 'mantis doctor' "$work/said" || fail "init does not say where to look"
    echo "smoke: no backend is installed here, and Mantis says so"
    exit 0
fi
[ -n "$here" ] || { cat "$work/doctor"; fail "doctor names no backend and does not fail"; }
expect 0 mantis init demo

# From the example to a proof that somebody else has checked again.
through() {
    local wrong hash spec
    cd "$work/$1"
    expect 2 mantis check
    hash=$(mantis spec hash)
    expect 0 mantis spec approve --hash "$hash"
    expect 0 mantis check
    if [ "$2" = sandbox ] && grep "without a sandbox" "$work/said"; then fail "$1 has no sandbox"; fi
    for wrong in wrong*; do
        # 1: checked and refused. Anything else says nothing about the candidate.
        expect 1 mantis check "$wrong"
    done
    expect 0 mantis bundle --candidate candidate -o proof.mantis
    expect 3 mantis recheck proof.mantis
    expect 0 mantis recheck --task-hash "$hash" proof.mantis
    spec=(proof.mantis/spec/*)
    echo >>"${spec[0]}"
    expect 1 mantis recheck --task-hash "$hash" proof.mantis
    cd "$work"
}
need=any
[ $# = 0 ] || need=sandbox
through demo "$need"
for backend in $here; do
    case $backend in
        evm) example=math ;;
        lean) example=select ;;
        *) example=mod-add ;;
    esac
    expect 0 mantis init "$backend" --example "$backend/$example"
    through "$backend" "$need"
done
echo "smoke: init, approve, check, bundle and recheck work with ${here//$'\n'/ }"
