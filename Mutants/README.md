# Machine-code mutation checks

The original dependency, wrapper, reviewed specifications, and existing proofs
are unchanged. The two historical mutants are compiled from independent copies
that live outside this package, in `mutants/` next to the `code-verification`
checkout (see "Regenerate the exports" in the top-level README):

* `mutants/Erigon/alloy-rlp`: only the residual-byte rejection in `decode_exact`
  was deleted from `crates/rlp/src/decode.rs` ([`Erigon.patch`](../mutation-campaign/mutants/Erigon.patch)).
* `mutants/Besu/alloy-rlp`: only the explicit-low-single-byte rejection was
  deleted from `Header::decode` in `crates/rlp/src/header.rs` ([`Besu.patch`](../mutation-campaign/mutants/Besu.patch)).

Each sibling `Implementation/` is a copy of the original wrapper
([`mutation-campaign/mutants/<Name>/Implementation`](../mutation-campaign/mutants)). Its Rust
sources are byte-identical; only the manifest's dependency path differs.
The exporter uses pinned Rust 1.98.1, AArch64 musl, and the original deterministic
code-generation flags. Besu retains the original `header_only` build mode.

| Mutant / export | Input | Reviewed spec | Actual machine output |
| --- | --- | --- | --- |
| Erigon / `rlp_decode_exact_u64` | `01 00` | `(lo,hi,consumed,error) = (0,0,0,7)` | `(1,0,2,0)`, return 0 |
| Besu / `rlp_header_decode` | `81 01` | `(list,length,consumed,error) = (0,0,0,2)` | `(0,1,1,0)`, return 0 |

`Erigon.lean` and `Besu.lean` construct concrete placements, borrowed read-only
inputs, writable outputs, and (for Erigon) stack scratch and library constants.
Both prove placement validity, loaded code and input, AAPCS entry, actual `Steps`
execution, normal `Returned`, and every byte of the output record.
`counterexample` combines entry facts and the execution with TWO contradictions
of the unchanged spec: the return code, and the whole 32-byte output record
(`output_record_differs`). Besu additionally proves `not_header_contract`, the
negation of the original `headerDecodeSpec` subroutine contract.

The `relocs_ok` field of `CodeBlock.Placeable` is a `Prop`-valued `match` on the
relocation kind (`relocInRange`/`CodeRelocInRange`), so Lean's instance search
cannot synthesise `Decidable` for it and a bare `decide` fails. Both modules
therefore unfold the range predicates (`BranchInRange`, `AdrpInRange`,
`AdrInRange`, `Lo12Aligned`, `Imm19InRange`, `TstBr14InRange`, `Prel32InRange`)
and then decide each relocation. Plain integer alignments and the nil tail are
closed by `decide`/`simp`.

Execution uses the shared ISA's `execUntilPC_steps` soundness theorem. Concrete
results use `decide +kernel`, ordinary kernel reduction, not native evaluation.
No external hooks, instruction overrides, synthetic replacement instructions,
or allocator assumptions are installed. Erigon's uncalled external functions
have no hooks and are not mapped executable. This is a proof about the exported
relocatable object code, not an ELF-linkage witness. Boilerplate ELF language
in the exporter's generated module header does not supply such a witness.

## Reproduce

From `code-verification/arm64-semantics` (proof-only, against the committed exports):

```sh
ulimit -S -s 524288
lake -d CaseStudies/AlloyRlp build
./scripts/axiom-audit --strict --batch \
  CaseStudies.AlloyRlp.Theorems CaseStudies.AlloyRlp.Mutants
```

With `ALLOY_RLP_REGENERATE=true` and the two external copies present, Lake tracks the external wrapper/dependency inputs and both generated binary
sidecars. `Erigon/translation.toml` and `Besu/translation.toml` can also be passed
to `rust-obj2lean --check`, using the respective directory as `--out-dir`.

Permanent Lean regression checks are in `Testing/Mutants.lean`. Each external
wrapper has a new `tests/mutant.rs` that asserts its concrete ABI result and
checks the other bug class remains rejected. Besu additionally tests all 128
low payload bytes. Run with `cargo +1.98.1 test --release --locked --target
aarch64-unknown-linux-musl --test mutant`, using the original no-vectorization
flags and, for Besu, `--cfg header_only`.

## Additional mutation campaign (mutants2)

Twenty-two additional independently compiled mutants are killed by kernel-checked
machine-code witnesses. Their source patches, baseline SHA-256 hashes, preparation
scripts and native regression fixtures are in [`mutation-campaign/mutants2`](../mutation-campaign/mutants2).
No mutant survived these witnesses;
this is a targeted mutation campaign, not an exhaustive claim about possible bugs.

| Mutant | Concrete input | Source-level bug |
| --- | --- | --- |
| [LongLeadingZero](LongLeadingZero.lean) | `b9 00 38` + 56 zero bytes | Accept leading zero in long-form length |
| [LongShortSize](LongShortSize.lean) | `b8 01 80` | Accept short payload encoded using long form |
| [PayloadBounds](PayloadBounds.lean) | `82 80` | Remove payload-versus-buffer bounds check |
| [LengthWrap](LengthWrap.lean) | `b9 01 38` + 56 zero bytes | Truncate decoded length to u8, wrapping 312 to 56 |
| [HeaderListFlag](HeaderListFlag.lean) | `c0` | Lose list/string discriminator in ABI record |
| [HeaderConsumed](HeaderConsumed.lean) | `80` | Header consumed count off by one |
| [WrongError](WrongError.lean) | `b9 00 38` | Classify leading-zero length as noncanonical size |
| [HeaderBoundary](HeaderBoundary.lean) | `b8 38` + 56 zero bytes | Reject valid long-form size at 56-byte boundary |
| [IntegerLeadingZero](IntegerLeadingZero.lean) | `82 00 01` | Integer fast path accepts a multi-byte leading zero |
| [IntegerSingleByte](IntegerSingleByte.lean) | `81 01` | Integer fast path accepts a noncanonical explicit low byte |
| [IntegerZero](IntegerZero.lean) | `00` | Accept literal 00 as integer zero instead of requiring 80 |
| [IntegerOverflow](IntegerOverflow.lean) | `89 01` + 8 zero bytes | Use wrong integer width, accepting a nine-byte u64 |
| [IntegerEndian](IntegerEndian.lean) | `88 01 02 03 04 05 06 07 08` | Load integer fast path with host little-endian order |
| [ExactTrailingArray](ExactTrailingArray.lean) | `a0` + 32 `01` bytes + `00` | Exact array decoder accidentally uses prefix-decoding mode |
| [ListAsString](ListAsString.lean) | `c0` | String-payload export calls list decoder |
| [StringAsList](StringAsList.lean) | `80` | List-payload export calls string decoder |
| [PayloadConsumed](PayloadConsumed.lean) | `81 80` | Payload decoder reports only header bytes as consumed |
| [EncodeZero](EncodeZero.lean) | u64 value 0, capacity 3 | Integer encoder emits literal 00 for zero |
| [EncodeNonminimal](EncodeNonminimal.lean) | string header, payload length 55, capacity 3 | Encoder uses long header for 55-byte payload |
| [EncodeMiscount](EncodeMiscount.lean) | string header, payload length 0, capacity 3 | Header encoder returns one too many bytes written |
| [EncodeListFlag](EncodeListFlag.lean) | list header, payload length 0, capacity 3 | Header encoder ignores requested list flag |
| [VecGrowthLoss](VecGrowthLoss.lean) | `c1 01`; old vector `[7]`, length/capacity 1 | Drop the old element instead of growing a full vector |

Each module proves `placement_valid`, `entry_valid`, `code_loaded`, `memory_valid`,
`input_loaded`, `execution`, `returned`, `actual_result`, `spec_separates`,
`<lowerCamelName>_violates_spec`, and `counterexample`. The witness bundles placement
validity, an AAPCS entry with actual argument registers, loaded code, read-only
input, disjoint writable output/scratch, normal return, relational `Steps`, and a
mismatch against the unchanged spec's return code or complete output buffer.
`expectedCode` and `expectedRecord` are applications of the existing spec functions,
not replacement specifications. All concrete proof computations use `decide` or
`decide +kernel`. No hooks or allocator behavior assumptions are installed.
These are relocatable-object witnesses; no stock-linked ELF witness is claimed.

For `EncodeMiscount`, every output byte agrees with the reviewed encoder model,
but the returned byte count is wrong. The disjunction in `violates_spec` deliberately
covers that ABI failure. `EncodeNonminimal` calls the actual pinned stock musl
`memcpy` object extracted by the unchanged `Implementation/build-memory.sh`;
its execution has no external-call hook.

`VecGrowthLoss` compiles the unchanged `tier_c_heap.rs` adapter through a small
`alloc`-only crate shell, retaining the original `HeapOut` layout. Its sole RLP
source mutation pops one old element whenever `decode_append` would need to grow
a full vector, then pushes the decoded element. On `old=[7]`, capacity 1 and input
`c1 01`, the machine returns `[1]` with length 1 and consumed 2. The reviewed
`decodeAppendU64` requires `[7,1]`. `length_violates_spec` proves the length mismatch
independently of the allocator's choice of result pointer or capacity, as required
by the existential append postcondition. This mutant avoids allocation on its
witness path; its unresolved, uncalled allocator symbols have no executable mapping
or hooks. Native regression fixtures additionally start with a real allocated Vec
and check that spare capacity preserves the old element.

### Reproduce the additional campaign

From this package directory, with the pinned `alloy-rlp` checkout next to
`code-verification` (the default `--upstream`; the default `--work` is
`mutants2/` next to it):

```sh
python3 mutation-campaign/mutants2/prepare.py
python3 mutation-campaign/mutants2/run.py export
python3 mutation-campaign/mutants2/run.py check
python3 mutation-campaign/mutants2/run.py test
ulimit -S -s 524288
lake build
../../scripts/axiom-audit --strict --batch \
  CaseStudies.AlloyRlp.Theorems CaseStudies.AlloyRlp.Mutants
```

The preparation script verifies all baseline source hashes before creating copies,
and writes relative `crate_dir` paths plus `mutation-campaign/mutants2/work-root.txt`. It preserves
existing progress statuses. Re-run it with `--package` when invoking from elsewhere.
`run.py` accepts `--only <names...>`, `--jobs`, and `--logs`. It checks the exporter
byte-for-byte and runs two native AArch64-musl tests per mutant with the same
Rust 1.98.1 deterministic codegen flags. Logs/build products and Rust source copies
stay under the selected work directory. The tracked `.patch` files document the
source changes; no reviewed source, spec or existing proof is modified.

The default (proof-only) build uses the tracked generated Lean modules and binary
sidecars without needing external Rust checkouts. Lake traces all 22 additional
sidecars in this mode. With `ALLOY_RLP_REGENERATE=true` it additionally tracks the prepared
wrapper/dependency sources and regenerates these exports alongside Erigon/Besu.
The root command `lake build CaseStudies.AlloyRlp` is not a target in this engine
checkout; the equivalent full package command is `lake -d CaseStudies/AlloyRlp build`
from the engine directory, or `lake build` from this package.
