#!/usr/bin/env bash
# Installs Mantis for you alone, without sudo.
#
#   ./install.sh                 into ~/.local/bin, with completions for the shells that are there
#   ./install.sh --prefix DIR    into DIR/bin
#   ./install.sh --uninstall     removes what it has installed; your projects and lemmas stay
#
# In an unpacked release it installs the program beside it. In the source tree (scripts/install.sh) it
# builds the program first, which needs Rust.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
prefix="$HOME/.local" uninstall=0
while [ $# -gt 0 ]; do
    case "$1" in
        --prefix) prefix=${2:?--prefix needs a folder}; shift 2 ;;
        --uninstall) uninstall=1; shift ;;
        -h | --help) awk 'NR > 1 { if (!/^#/) exit; sub(/^# ?/, ""); print }' "$0"; exit 0 ;;
        *) echo "install: unknown argument: $1" >&2; exit 2 ;;
    esac
done
bin="$prefix/bin/mantis"
bash_file="$prefix/share/bash-completion/completions/mantis"
zsh_file="$prefix/share/zsh/site-functions/_mantis"
fish_file="$prefix/share/fish/vendor_completions.d/mantis.fish"

if [ "$uninstall" = 1 ]; then
    for f in "$bin" "$bash_file" "$zsh_file" "$fish_file"; do
        if [ -e "$f" ]; then rm -f -- "$f" && echo "Removed $f"; fi
    done
    exit 0
fi

if [ -x "$here/mantis" ]; then
    program="$here/mantis"
elif [ -f "$here/../Cargo.toml" ]; then
    command -v cargo >/dev/null || { echo "install: building Mantis needs Rust: https://rustup.rs" >&2; exit 1; }
    (cd "$here/.." && cargo build --locked --release -p mantis)
    program="${CARGO_TARGET_DIR:-$here/../target}/release/mantis"
else
    echo "install: there is no program beside this script" >&2
    exit 1
fi
# macOS does not start what a browser has downloaded and Apple has not signed. Whether to trust it is not for a script to say.
if [ "$(uname -s)" = Darwin ] && xattr -p com.apple.quarantine "$program" >/dev/null 2>&1; then
    echo "install: macOS has marked this as a download, and will not start it, because Apple has not signed it." >&2
    echo "Compare the archive with its SHA-256 on the page of the release. If you trust it, remove the mark and try again:" >&2
    printf '  xattr -dr com.apple.quarantine %q\n' "$here" >&2
    exit 1
fi
"$program" --version >/dev/null || { echo "install: the program does not run on this system" >&2; exit 1; }

mkdir -p "$(dirname "$bin")"
# Under another name first: a running Mantis keeps its file, and nobody sees half of one.
cp "$program" "$bin.new" && chmod 755 "$bin.new" && mv -f "$bin.new" "$bin"
for s in bash zsh fish; do
    command -v "$s" >/dev/null || continue
    file="${s}_file"
    mkdir -p "$(dirname "${!file}")"
    "$bin" completions "$s" >"${!file}"
done
echo "Installed $("$bin" --version) as $bin"
case ":$PATH:" in
    *":$prefix/bin:"*) ;;
    *) echo "$prefix/bin is not in your PATH. Add this line to the file your shell reads at the start:"
       echo "  export PATH=\"$prefix/bin:\$PATH\"" ;;
esac
echo "Next: mantis doctor"
