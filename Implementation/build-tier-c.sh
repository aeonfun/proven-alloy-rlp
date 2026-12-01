#!/bin/sh
# The exporter has no Cargo-feature option. Build the fixed-size export from
# the SAME wrapper crate with its opt-in feature, retaining only that function.
# All other roots use the normal exporter path, with unchanged Tier A/B features.
set -eu
sh build-memory.sh
sysroot="$(rustc +1.98.1 --print sysroot)"
host="$(rustc +1.98.1 -vV | awk '/^host: / {print $2}')"
commit="$(rustc +1.98.1 -vV | awk '/^commit-hash: / {print $2}')"
cargo_home="${CARGO_HOME:-$HOME/.cargo}"
target_dir="$(pwd)/build/tier-c-target"
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1
export CARGO_PROFILE_RELEASE_PANIC=abort
export CARGO_PROFILE_RELEASE_LTO=off
export RUSTFLAGS="-C codegen-units=1 -C relocation-model=static -C target-cpu=generic -C no-vectorize-slp -C no-vectorize-loops --cfg tier_c --remap-path-prefix=$cargo_home/registry/src=/cargo-registry --remap-path-prefix=$target_dir=/cargo-target --remap-path-prefix=$sysroot/lib/rustlib/src/rust=/rustc/$commit"
cargo +1.98.1 rustc --release --locked --lib --features fixed-size \
  --target aarch64-unknown-linux-musl --target-dir "$target_dir" \
  -- --emit=obj=build/tier_c_fixed.o
"$sysroot/lib/rustlib/$host/bin/gcc-ld/ld.lld" -r --gc-sections \
  --undefined=rlp_encode_fixed_size_u64 build/tier_c_fixed.o \
  -o build/tier_c_fixed_pruned.o
