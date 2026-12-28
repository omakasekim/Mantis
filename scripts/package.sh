#!/usr/bin/env bash
# Makes the archive of a release for this system, and tries it in a throwaway home.
#
#   scripts/package.sh [--out DIR] [--target TRIPLE] [--need BACKEND,...]
#
# It is tried with every backend that is installed. Those of --need have to be.
# On Linux the program is linked with musl and runs on any distribution (needs the target
# <arch>-unknown-linux-musl of rustup, and musl-gcc). Prints the path of the archive last.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd -P)
cd "$ROOT"
out="$ROOT/dist" target="" need=""
while [ $# -gt 0 ]; do
    case "$1" in
        --out) out=${2:?--out needs a folder}; shift 2 ;;
        --target) target=${2:?--target needs a triple}; shift 2 ;;
        --need) need=${2:?--need needs backends}; shift 2 ;;
        -h | --help) awk 'NR > 1 { if (!/^#/) exit; sub(/^# ?/, ""); print }' "$0"; exit 0 ;;
        *) echo "package: unknown argument: $1" >&2; exit 2 ;;
    esac
done
arch=$(uname -m)
case "$(uname -s)" in
    Darwin) system=macos; [ -n "$target" ] || target="${arch/arm64/aarch64}-apple-darwin" ;;
    Linux) system=linux; [ -n "$target" ] || target="${arch/arm64/aarch64}-unknown-linux-musl" ;;
    *) echo "package: only macOS and Linux" >&2; exit 2 ;;
esac
version=$(sed -n 's/^version = "\(.*\)"/\1/p' Cargo.toml | head -1)
name="mantis-$version-$system-${target%%-*}"
TARGET=${CARGO_TARGET_DIR:-$ROOT/target}/ship

export MACOSX_DEPLOYMENT_TARGET=13.0
RUSTFLAGS="--remap-path-prefix=$ROOT=. --remap-path-prefix=$HOME=~" \
    cargo build --locked --release -p mantis --target "$target" --target-dir "$TARGET"

work=$(mktemp -d "${TMPDIR:-/tmp}/mantis-package.XXXXXX")
trap 'rm -rf -- "${work:?}"' EXIT
folder="$work/$name"
mkdir -p "$folder/docs"
cp "$TARGET/$target/release/mantis" "$folder/"
cp README.md CHANGELOG.md CONTRIBUTING.md LICENSE THIRD-PARTY-NOTICES.txt "$folder/"
for f in docs/*.md; do
    # What is not in the archive is in the repository.
    sed "s#](\.\./crates/#](https://github.com/omakasekim/Mantis/blob/v$version/crates/#g" "$f" >"$folder/$f"
done
python3 -I scripts/gate-scan.py links "$folder"
cp scripts/install.sh "$folder/"
mkdir -p "$out"
# Without the name of whoever packs it.
case $(tar --version 2>/dev/null) in
    *GNU*) owner=(--owner=0 --group=0 --numeric-owner) ;;
    *) owner=(--uid 0 --gid 0 --uname '' --gname '') ;;
esac
COPYFILE_DISABLE=1 tar -C "$work" "${owner[@]}" -czf "$out/$name.tar.gz" "$name"
python3 -I scripts/gate-scan.py names "$out/$name.tar.gz"
(cd "$out" && if command -v sha256sum >/dev/null; then sha256sum "$name.tar.gz"; else shasum -a 256 "$name.tar.gz"; fi >"$name.tar.gz.sha256")

# As somebody would who has just downloaded it.
mkdir "$work/new" "$work/home"
tar -C "$work/new" -xzf "$out/$name.tar.gz"
if [ "$system" = macos ]; then
    # With the mark that a browser leaves: it says what to do, before macOS refuses it with a window.
    cp -R "$work/new/$name" "$work/marked"
    xattr -w com.apple.quarantine "0083;00000000;Browser;" "$work/marked/mantis"
    if said=$(env -i HOME="$work/home" PATH="/usr/bin:/bin:/usr/sbin:/sbin" "$work/marked/install.sh" 2>&1); then
        echo "package: install.sh does not notice that macOS will block the program" >&2
        exit 1
    fi
    grep -q "xattr -dr com.apple.quarantine .*/marked" <<<"$said"
    [ ! -e "$work/home/.local" ]
fi
env -i HOME="$work/home" PATH="/usr/bin:/bin:/usr/sbin:/sbin" TMPDIR="$work" "$work/new/$name/install.sh"
# The home is new, the checkers are those of this computer.
checkers=("ELAN_HOME=${ELAN_HOME:-$HOME/.elan}" "RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup}")
for v in "${!MANTIS_@}"; do checkers+=("$v=${!v}"); done
asked=("$version")
while read -r -d , backend; do [ -z "$backend" ] || asked+=("$backend"); done <<<"$need,"
env -i HOME="$work/home" PATH="$work/home/.local/bin:$PATH" TMPDIR="$work" "${checkers[@]}" scripts/smoke.sh "${asked[@]}"
env -i HOME="$work/home" PATH="/usr/bin:/bin:/usr/sbin:/sbin" TMPDIR="$work" "$work/new/$name/install.sh" --uninstall
[ ! -e "$work/home/.local/bin/mantis" ]
echo "$out/$name.tar.gz"
