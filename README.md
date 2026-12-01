<p align="center">
  <img src="docs/assets/readme-hero.jpg" alt="proven-alloy-rlp - Machine-checked proofs for Ethereum RLP. 357 theorems, 24 mutants killed, 0 assumptions." width="100%" />
</p>

<p align="center">
  <strong>Star us&nbsp;❤️&nbsp;→</strong>&nbsp;&nbsp;
  <a href="https://github.com/aeonfun/proven-alloy-rlp/stargazers"><img src="docs/assets/btn-star.svg" alt="Star proven-alloy-rlp on GitHub" height="34" align="absmiddle"></a>&nbsp;&nbsp;
  <a href="https://x.com/aeonframework"><img src="docs/assets/btn-x.svg" alt="@aeonframework on X" height="34" align="absmiddle"></a>&nbsp;&nbsp;
  <a href="https://bankr.bot/discover/0xbf8e8f0e8866a7052f948c16508644347c57aba3"><img src="docs/assets/btn-bankr.svg" alt="$AEON on Bankr" height="34" align="absmiddle"></a>
</p>

<p align="center">
  <strong>The compiled machine code of alloy-rlp, proved correct for every input.</strong><br/>
  Lean 4 proofs over real AArch64 bytes: matches the Ethereum RLP spec, memory-safe, no allocator assumptions left.
</p>

<div align="center">

[![theorems](https://img.shields.io/badge/theorems-357%2F357%20clean-F4EFE1?style=flat-square&labelColor=0d0c0a)](#audit-results)
[![mutants](https://img.shields.io/badge/mutants-298%2F298%20killed-F4EFE1?style=flat-square&labelColor=0d0c0a)](#defense-in-depth)
[![allocator](https://img.shields.io/badge/allocator%20assumptions-0-F4EFE1?style=flat-square&labelColor=0d0c0a)](#what-is-proved)
[![lean](https://img.shields.io/badge/Lean%204-arm64--semantics-F4EFE1?style=flat-square&labelColor=0d0c0a)](https://github.com/google-deepmind/code-verification)
[![license](https://img.shields.io/badge/license-MIT-F4EFE1?style=flat-square&labelColor=0d0c0a)](LICENSE)

</div>

**Math proofs, checked by a computer, that the compiled AArch64 machine code of [`alloy-rlp`](https://github.com/alloy-rs/rlp) v0.3.17 matches the Ethereum RLP specification and is memory-safe for every possible input.**

Most audits read Rust source code and run tests. That catches many bugs, but tests only check the inputs someone thought to write, and source reviews cannot catch compiler bugs, ABI mismatches, or allocator misbehavior. This repo goes further: it compiles `alloy-rlp` v0.3.17 to real AArch64 (64-bit ARM) machine bytes, loads those bytes into [Lean 4](https://lean-lang.org) via DeepMind's [`code-verification`](https://github.com/google-deepmind/code-verification) (`arm64-semantics`) framework, and proves correctness and memory safety across every possible input. The Lean kernel refuses the build if a single step is wrong.

What this buys:

- **Every possible input, not a test suite.** Proofs quantify over all byte slices, integers, lengths, and nested lists (not sampled test vectors).
- **Real machine code, not source.** Proofs run over the actual compiled ARM64 instruction bytes and relocations, so compiler optimizations and low-level UB cannot hide.
- **Zero allocator assumptions left.** Heap-allocating decoders and encoders run against Rust's stock musl `mallocng` allocator, and the allocator's own `malloc`, `realloc`, and `free` entry contracts are proved too. Every heap export has a completely assumption-free `_unconditional` theorem.

---

## Why `alloy-rlp`?

**RLP (Recursive Length Prefix)** is the serialization format at the bottom of Ethereum's execution layer. Every block header, transaction, receipt, withdrawal, and Merkle Patricia Trie node is RLP-encoded.

Because RLP is consensus-critical, even a tiny parsing discrepancy can split the network or open a DoS vector:
- If one client accepts trailing bytes or a non-canonical single-byte prefix (`0x81 0x01`) while another rejects it, nodes disagree on block or transaction validity (both real historical bugs in Erigon and Besu, reproduced as compiled mutants in [`Mutants/`](Mutants/)).
- If a decoder miscomputes a length or overflows an allocation on hostile network bytes, a node can panic, corrupt memory, or exhaust RAM.

**What relies on `alloy-rlp`:**
- Originated as Reth's RLP implementation (`reth_rlp`) and now serves as the standard Rust RLP crate across the Alloy ecosystem.
- Over **34.8 million downloads** on [crates.io](https://crates.io/crates/alloy-rlp) (8.8M in the last 90 days) across 121+ downstream crates, powering **Reth**, **Foundry**, **Alloy**, **op-reth / Kona**, and much of the modern Rust Ethereum stack.
- This repo verifies **`alloy-rlp` v0.3.17** (the current release).

---

## What is proved

Every planned tier is proved with **zero remaining allocator assumptions** and **zero `sorry`, `admit`, custom axioms, `native_decide`, or `@[implemented_by]`**:

| Tier | Coverage | Exports & Theorems | Status |
|---|---|---|---|
| **Tier A** (non-allocating) | `Header` (`decode`, `encode`, `length`), decoders for `bool`, `u8`-`u128`, `[u8; 20]`, `[u8; 32]`, `decode_exact`, scalar/bytes/list encoders & lengths, UTF-8 validator equivalence, 2 encode/decode round-trip theorems | 30/30 | **Proved** |
| **Tier B** (heap) | Decode `Vec<u8>`, `Bytes`, `String`, `Vec<u64>`; encode `u64` and bytes to `Vec<u8>` via stock musl `mallocng` (terminal OOM excluded whenever resources fit) | 6/6 (`_unconditional`) | **Proved** |
| **Tier C** (non-heap) | Streaming cursor (`Rlp::new`, `Rlp::get_next::<u64>`, plus composition), `NonZeroU64` decode/encode/length, `str` encode/length, `encode_fixed_size::<u64>`, `encode_iter` | 9/9 | **Proved** |
| **Tier C** (heap) | `Header::decode_raw`, in-place `decode_append_u64`, nested `Vec<u64>` and `Vec<Vec<u8>>` decode, encode, and length | 8/8 (`_unconditional`) | **Proved** |
| **Allocator** (`mallocng`) | Stock musl 1.2.5 `malloc`, `realloc`, and `free` entry contracts proved at every valid (`Placeable`) placement (`Theorems/AllocatorContractProved.lean`), discharging the `hAlloc` premise for all 14 heap theorems (`Theorems/HeapUnconditional.lean`) | 3/3 entries | **Proved** |
| **Mutants** | Historical Erigon trailing-bytes bug (`01 00`), Besu `0x81` single-byte bug (`81 01`), plus 22 additional compiled bug classes | 24/24 mutants | **Killed** |

### Audit results

Full default build (`3,176` jobs, including `Testing/`) audited with DeepMind's `./scripts/axiom-audit --strict`:

```text
[axiom_audit] scope=CaseStudies.AlloyRlp.Theorems theorems=357 clean=357 dirty=0 culprits=0
[trusted_closure] scope=CaseStudies.AlloyRlp.Theorems theorems=357 without_alloc=129 with_alloc=228 violations=0
[axiom_audit] scope=CaseStudies.AlloyRlp.Mutants theorems=298 clean=298 dirty=0 culprits=0
[trusted_closure] scope=CaseStudies.AlloyRlp.Mutants theorems=298 without_alloc=55 with_alloc=243 violations=0
```

No DeepMind trusted file was edited. No spec-vs-code bugs were found in `alloy-rlp` v0.3.17.

---

## Defense in depth

A machine-checked proof is only as trustworthy as its specification and CPU model. Five independent checks verify everything outside the Lean kernel:

| Check | What was tested | Result |
|---|---|---|
| **Non-vacuity** ([`Theorems/NonVacuity*.lean`](Theorems/NonVacuity.lean)) | Concrete satisfying input, memory, and real `mallocngIface` witnesses for every authored public theorem | **85/85** non-vacuous |
| **Compiled mutants** ([`Mutants/`](Mutants/), [`mutation-campaign/mutants2/`](mutation-campaign/mutants2/)) | 24 real bug classes (Erigon trailing bytes, Besu `0x81`, leading zeros, length wrap, integer overflow, list/string confusion, non-minimal encoders, lost `Vec` element, etc.) compiled to ARM64 | **24/24** provably violate the spec (298 theorems) |
| **Cross-library fuzzing** | 61,140 decode inputs and 110,343 encode requests across 39 exports against our Lean spec models, `go-ethereum` v1.17.10, and `pyrlp` 5.0.0, plus **1.08 billion** coverage-guided ASan runs | **0** spec disagreements, **0** crashes, **0** accept/reject diffs |
| **ARM64 model vs real silicon** ([`Testing/NativeIsa*.lean`](Testing/NativeIsa.lean)) | **2.46 million** random CPU states across all 4,233 distinct ARM64 instructions executed by the binaries (including the allocator) on native ARM64 hardware | **0** mismatches (only alignment-fault checks where the Lean model is stricter than hardware) |
| **Spec reviews & strengthening** | Independent spec reviews + machine-checked "new implies old" lemmas ([`Theorems/SpecStrengthening*.lean`](Theorems/SpecStrengtheningTierB.lean)) | No spec contradicts RLP or `alloy-rlp`; all tightening changes verified monotonic |

---

## What it does not prove (known limits)

To trust the result, you trust four things: the Lean 4 kernel, DeepMind's `arm64-semantics` CPU/OS model, `rust-obj2lean`'s object extraction, and the pure RLP specs in [`Spec/`](Spec/). Read [`Spec/`](Spec/) before trusting any claim.

Key scope limits:

- **Standalone C-ABI wrapper, not a linked client binary.** Proofs cover the exported `extern "C"` wrapper functions over `alloy-rlp`, not `alloy-rlp` inlined inside a downstream Ethereum client ELF (no final executable ELF linkage witness is claimed).
- **Single-threaded allocator.** The `mallocng` contracts assume single-threaded execution (`__libc.need_locks == 0`), matching DeepMind's upstream model.
- **Resource preconditions on heap exports.** Heap contracts hold whenever the starting state has enough physical memory and free virtual address space (never assuming allocation succeeds without resources). Tier B and 5 of 8 Tier C heap exports use linear memory bounds; nested `Vec<Vec<u8>>` decode keeps a coarse quadratic VA bound (covering charged extents up to 356,785 bytes), and nested encode/length charge a 64 KiB minimum block per nonempty child in the formal accounting (real RSS is far smaller).
- **Minor spec fidelities.** Some decode error precedences follow `alloy-rlp`'s order; `Header::decode` returns list payloads unchecked (matching `alloy-rlp`); UTF-8 validity rests on a hand-written Lean predicate (proved equal to `alloy-rlp`'s validator in Tier A); one rare custom error maps to a catch-all code.

---

## Verify it yourself

You can re-typecheck every proof and run DeepMind's strict axiom and trust-closure audit locally against the committed machine-code exports. You need [elan](https://github.com/leanprover/elan) (it installs the pinned Lean `v4.34.0` toolchain on first build), plus what DeepMind's engine needs to generate its own verified base libraries (musl, `mallocng`, Rust std): Rust 1.98.1 and `ld.lld`. Plan for 32 GB of RAM or more.

```sh
rustup toolchain install 1.98.1 --profile minimal \
  --target aarch64-unknown-linux-musl,aarch64-unknown-linux-gnu --component rust-src,llvm-tools
sudo apt install lld   # or your platform's LLVM linker
```

```sh
git clone https://github.com/google-deepmind/code-verification.git
git -C code-verification checkout b0f729a
git clone https://github.com/aeonfun/proven-alloy-rlp.git \
  code-verification/arm64-semantics/CaseStudies/AlloyRlp

cd code-verification/arm64-semantics
ulimit -S -s 524288
lake -d CaseStudies/AlloyRlp build
./scripts/axiom-audit --strict --batch CaseStudies.AlloyRlp.Theorems CaseStudies.AlloyRlp.Mutants
```

The default build is proof-only for this package: it checks the committed `Generated/*.{lean,bin}` and `Mutants/*/Generated/*.{lean,bin}` exports and never re-exports `alloy-rlp` (no Zig, no `alloy-rlp` checkout, no mutant workspaces).

### Regenerate the exports (optional)

To rebuild this package's machine code from source instead, set `ALLOY_RLP_REGENERATE=true`. On top of the toolchain above this needs Zig 0.16.0 (musl `mallocng` export), `ld.lld` from the Rust toolchain, and the AArch64 binutils (`aarch64-linux-gnu-nm`, `aarch64-linux-gnu-ar`). Paths are relative, so the external sources must sit next to the `code-verification` checkout:

```text
workspace/
  code-verification/              google-deepmind/code-verification @ b0f729a
    arm64-semantics/CaseStudies/AlloyRlp/   this repo
  alloy-rlp/                      alloy-rs/rlp @ v0.3.17 (09b1e5b)
  mutants/{Erigon,Besu}/          mutation-campaign/mutants/<Name>/Implementation + alloy-rlp with <Name>.patch applied
  mutants2/                       written by mutation-campaign/mutants2/prepare.py (22 more mutants)
```

```sh
git clone --branch v0.3.17 https://github.com/alloy-rs/rlp.git alloy-rlp
cd code-verification/arm64-semantics/CaseStudies/AlloyRlp
python3 mutation-campaign/mutants2/prepare.py      # checks baseline hashes, then writes ../../../../mutants2
ALLOY_RLP_REGENERATE=true lake build
```

[`Mutants/README.md`](Mutants/README.md) covers the mutant campaign and its native regression tests in detail.

---

## Layout

This repo root is the Lean package itself (`arm64-semantics/CaseStudies/AlloyRlp` inside `code-verification`):

```text
Spec/             trusted pure RLP specs, C-ABI memory contracts, and allocator contract (read this first)
SpecExamples.lean 685 executable `by decide` specification examples
Proofs/           1,960 internal machine-code proof modules (symbolic execution, loops, allocator entry ports)
Theorems/         65 public theorem modules checked by `axiom-audit` (tiers, unconditional heap, non-vacuity)
Implementation/   Rust C-ABI wrapper crate over alloy-rlp v0.3.17 + native AArch64 musl tests
Generated/        compiled AArch64 machine code exported to Lean by `rust-obj2lean` (5 build views)
Mutants/          24 compiled bug mutants and 298 kernel-checked spec-violation proofs
Testing/          contract shape checks, aliasing/boundary witnesses, and native ARM64 ISA test adapter
mutation-campaign/ mutant source patches, wrapper crates, and reproduction scripts (`mutants/`, `mutants2/`)
scripts/          carried-placement mirroring helper
```

---

<details>
<summary><strong>Detailed ABI, allocator, and Tier C specification notes</strong></summary>

### Allocator contract & placement proofs

Upstream DeepMind `entries_ok` does not apply directly to this export's sparse allocator placement (`calloc`/`memset` are not extracted). `Testing/HeapAllocatorBridgeClosed.lean` proves why the upstream bundle cannot be instantiated directly (`calloc` head `0xfd` vs `0x0b`), `HeapAllocatorEntryClosure.lean` pins the 19 reachable paired blocks, and `Proofs/AllocatorEntry*.lean` ports the `free`, `malloc`, and `realloc` entry proofs directly to the carried placement.

Earlier heap theorems took `hAlloc : ∀ mpl, AllocatorContract mallocngIface mpl` as a premise, which was later proved false for unplaceable layouts (`jump26` truncates). `hAlloc` was restricted to valid (`Placeable`) placements (matching `subroutineOk`), non-vacuity of valid placements was proved in `Theorems/AllocatorPremiseChecks.lean`, and the full allocator contract was then proved outright in `Theorems/AllocatorContractProved.lean` to yield the 14 assumption-free `_unconditional` theorems in `Theorems/HeapUnconditional.lean`.

### Tier B OOM strengthening

All six Tier B heap exports (`Vec<u8>`, `Bytes`, `String`, `Vec<u64>` decoders and `u64`, bytes encoders) use `heapNoOomCallSpec` and exclude terminal OOM under `HeapResourcesFit`. Outcome refinement against the prior contracts is kernel-checked in `Theorems/SpecStrengtheningTierB.lean`, and concrete growth witnesses live in `Testing/TierBVectorNoOom.lean`.

### Tier C non-heap ABI (`--cfg tier_c`)

| C export | Specified behavior |
|---|---|
| `rlp_new(buf,len,cursor)` | Initializes a 16-byte borrowed cursor for the first outer list payload. Malformed inner items are deferred; failure preserves initial cursor bytes. |
| `rlp_get_next_u64(cursor,out)` | Writes 4 u64 words (`value`, `present`, `consumed`, `error`), distinguishing `Some(0)` from `None`. Success advances cursor; errors zero non-error words and leave cursor unchanged. `Theorems/RlpComposition.lean` proves `rlp_new` + `rlp_get_next_u64` composition. |
| `rlp_decode_nonzero_u64(buf,len,out)` | Positive canonical `u64` only, suffix permitted. Canonical zero returns code 13; malformed encodings retain structural error codes. |
| `rlp_encode_nonzero_u64`, `rlp_length_nonzero_u64` | Canonical positive `u64` encoding/length; raw zero returns `usize::MAX` with no output writes. |
| `rlp_encode_str`, `rlp_length_str` | Validates raw UTF-8 before encoding; invalid UTF-8 returns `usize::MAX` with no output writes. |
| `rlp_encode_fixed_size_u64(value,out,cap)` | Calls `encode_fixed_size::<u64, 9>` (inline `ArrayVec`), copying only initialized bytes. |
| `rlp_encode_iter_u64(buf,len,out,cap)` | Encodes aligned little-endian `u64` slice via `encode_iter` into one RLP list. |

### Tier C heap ABI (`--cfg tier_b --cfg tier_c_heap`)

| C export | Specified behavior & resource profile |
|---|---|
| `rlp_header_decode_raw(buf,len,out)` | 56-byte `RawOut`: string (`kind=0`) borrows payload; list (`kind=1`) transfers `Vec<ItemSpan>`. No reserve for `c0` prefixes; linear physical & VA reserves otherwise. |
| `rlp_decode_vec_u64(buf,len,out)` | Transfers `Vec<u64>` via 40-byte `HeapOut`. Linear physical slope (<= 64 B/byte) and linear VA reserve. |
| `rlp_decode_vec_vec_u8(buf,len,out)` | Transfers `Vec<OwnedBytes>` + every child `Vec<u8>` (list of integer lists, not strings). No reserve on header errors, strings, empty lists, or immediate child header errors; coarse VA bound up to 356,785 charged bytes otherwise. |
| `rlp_encode_vec_u64`, `rlp_length_vec_u64` | Encodes / measures aligned `u64` slice via owned temporary `Vec`. Linear physical & VA reserves. |
| `rlp_encode_vec_vec_u8`, `rlp_length_vec_vec_u8` | Encodes / measures slice of `ByteSlice` descriptors via owned temporary nested `Vec`s. Charges actual nonempty child count (64 KiB min block per child in formal accounting). |
| `rlp_decode_append_u64(buf,len,state)` | Mutates a live `Vec<u64>` in place via `HeapOut` raw parts on entry and exit (even on error; preceding items survive). No reserve when existing capacity suffices; linear physical & VA reserves otherwise. |

All Tier C strengthening lemmas are kernel-checked in `Theorems/SpecStrengtheningTierC.lean`. Repeated-child aliasing for nested encoders is checked in `Testing/NestedEncodeAliasing.lean`.

</details>

---

## Sources and credits

- **[`alloy-rlp`](https://github.com/alloy-rs/rlp) v0.3.17** (MIT / Apache-2.0) - the target Rust RLP library verified here.
- **[`google-deepmind/code-verification`](https://github.com/google-deepmind/code-verification)** (commit `b0f729a`) - the `arm64-semantics` engine, `rust-obj2lean` exporter, `mallocng` model, and `axiom-audit` checker.
- **[Lean 4](https://lean-lang.org)** - the proof assistant and trusted kernel.
- Built by **[Aeon](https://www.aeon.fun)**.

## License

MIT, see [`LICENSE`](LICENSE).
