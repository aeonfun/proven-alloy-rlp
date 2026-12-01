#!/bin/sh
# Stock musl 1.2.5, using the same extraction as VerifiedLibraries/Mallocng.
# Only tentative data symbols are materialized; no musl instructions are edited.
set -eu
sysroot="$(rustc +1.98.1 --print sysroot)"
host="$(rustc +1.98.1 -vV | awk '/^host: / {print $2}')"
libc="$sysroot/lib/rustlib/aarch64-unknown-linux-musl/lib/self-contained/libc.a"
expected=b03473b6f1efb72f700f561b4407a88885b37e0edb5cdb2a64de0df5499e813f
actual="$(sha256sum "$libc" | awk '{print $1}')"
test "$actual" = "$expected" || { echo "stock musl checksum mismatch" >&2; exit 1; }
mkdir -p build
zig cc -target aarch64-linux-musl -c common_bss.s -o build/common_bss.o
"$sysroot/lib/rustlib/$host/bin/gcc-ld/ld.lld" -r \
  -u malloc -u free -u realloc -u calloc -u posix_memalign \
  -u memcpy -u memmove -u memset \
  "$libc" build/common_bss.o -o build/musl_heap.o

# rustc emits its no-allocation-shim marker only in a final crate-type build.
# Extract that compiler-generated object, rather than replacing it with a hook.
cargo +1.98.1 rustc --release --locked --target aarch64-unknown-linux-musl \
  --target-dir build/shim-target --lib --crate-type staticlib -- --cfg tier_b
archive=build/shim-target/aarch64-unknown-linux-musl/release/liballoy_rlp_verified.a
member="$(aarch64-linux-gnu-nm -A -g -C "$archive" | \
  awk -F: '/ T __rustc::__rust_no_alloc_shim_is_unstable_v2$/ { print $2 }')"
test -n "$member"
aarch64-linux-gnu-ar p "$archive" "$member" > build/rust_alloc_shim.o
