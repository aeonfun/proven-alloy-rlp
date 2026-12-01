#!/bin/sh
# Reuse the stock musl 1.2.5 memcpy bundled with Rust 1.98.1, as the
# VerifiedLibraries/Musl campaign does. No source replacement or recompilation.
set -eu
sysroot="$(rustc +1.98.1 --print sysroot)"
host="$(rustc +1.98.1 -vV | awk '/^host: / {print $2}')"
libc="$sysroot/lib/rustlib/aarch64-unknown-linux-musl/lib/self-contained/libc.a"
expected=b03473b6f1efb72f700f561b4407a88885b37e0edb5cdb2a64de0df5499e813f
actual="$(sha256sum "$libc" | awk '{print $1}')"
test "$actual" = "$expected" || { echo "stock musl checksum mismatch" >&2; exit 1; }
mkdir -p build
"$sysroot/lib/rustlib/$host/bin/gcc-ld/ld.lld" -r --undefined=memcpy "$libc" -o build/musl_memcpy.o
