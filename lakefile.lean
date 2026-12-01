import Lake
open Lake DSL
open System (FilePath)

-- Use the repository's unchanged export driver and binary-input tracking.
open Lean Elab Command in
elab "include_lake_file " rel:str : command => do
  let curDir := (System.FilePath.mk (← read).fileName).parent.getD "."
  let path := curDir / rel.getString
  let src ← IO.FS.readFile path
  let env ← getEnv
  let ictx := Parser.mkInputContext src path.toString
  let mut pstate : Parser.ModuleParserState := {}
  let scope := (← get).scopes.head!
  while !ictx.atEnd pstate.pos do
    let (stx, pstate', msgs) := Parser.parseCommand ictx { env, options := scope.opts } pstate (← get).messages
    modify fun s => { s with messages := msgs }
    pstate := pstate'
    if Parser.isTerminalCommand stx then break
    withReader (fun ctx => { ctx with fileName := path.toString, fileMap := ictx.fileMap }) do
      elabCommandTopLevel stx

include_lake_file "../../scripts/LakeExports.lean"

def exportTargetSpecs : Array ExportTargetSpec := #[
  { name := "alloyRlpHeader"
    config := "Implementation/header-translation.toml"
    inputs := #[
      "Implementation/header-translation.toml",
      "Implementation/Cargo.toml",
      "Implementation/Cargo.lock",
      "Implementation/rust-toolchain.toml",
      "Implementation/src/lib.rs",
      "../../../../alloy-rlp/Cargo.toml",
      "../../../../alloy-rlp/crates/rlp/Cargo.toml",
      "../../../../alloy-rlp/crates/rlp/src/lib.rs",
      "../../../../alloy-rlp/crates/rlp/src/header.rs",
      "../../../../alloy-rlp/crates/rlp/src/error.rs",
      "../../../../alloy-rlp/crates/rlp/src/decode.rs",
      "../../../../alloy-rlp/crates/rlp/src/encode.rs"]
    outputs := #["Generated/AlloyRlpHeaderPlacedObj.lean", "Generated/AlloyRlpHeaderPlacedObj.bin"] },
  { name := "alloyRlp"
    config := "Implementation/translation.toml"
    inputs := #[
      "Implementation/build-memory.sh",
      "Implementation/translation.toml",
      "Implementation/Cargo.toml",
      "Implementation/Cargo.lock",
      "Implementation/rust-toolchain.toml",
      "Implementation/src/lib.rs",
      "../../../../alloy-rlp/Cargo.toml",
      "../../../../alloy-rlp/crates/rlp/Cargo.toml",
      "../../../../alloy-rlp/crates/rlp/src/lib.rs",
      "../../../../alloy-rlp/crates/rlp/src/header.rs",
      "../../../../alloy-rlp/crates/rlp/src/error.rs",
      "../../../../alloy-rlp/crates/rlp/src/decode.rs",
      "../../../../alloy-rlp/crates/rlp/src/encode.rs"]
    outputs := #["Generated/AlloyRlpPlacedObj.lean", "Generated/AlloyRlpPlacedObj.bin"] },
  { name := "alloyRlpHeap"
    config := "Implementation/heap-translation.toml"
    inputs := #[
      "Implementation/heap-translation.toml",
      "Implementation/build-heap.sh",
      "Implementation/common_bss.s",
      "Implementation/Cargo.toml",
      "Implementation/Cargo.lock",
      "Implementation/rust-toolchain.toml",
      "Implementation/src/lib.rs",
      "Implementation/src/tier_b.rs",
      "../../../../alloy-rlp/Cargo.toml",
      "../../../../alloy-rlp/crates/rlp/Cargo.toml",
      "../../../../alloy-rlp/crates/rlp/src/lib.rs",
      "../../../../alloy-rlp/crates/rlp/src/header.rs",
      "../../../../alloy-rlp/crates/rlp/src/error.rs",
      "../../../../alloy-rlp/crates/rlp/src/decode.rs",
      "../../../../alloy-rlp/crates/rlp/src/encode.rs"]
    outputs := #["Generated/AlloyRlpHeapPlacedObj.lean", "Generated/AlloyRlpHeapPlacedObj.bin"] },
  { name := "alloyRlpTierC"
    config := "Implementation/tier-c-translation.toml"
    inputs := #[
      "Implementation/tier-c-translation.toml",
      "Implementation/build-tier-c.sh",
      "Implementation/build-memory.sh",
      "Implementation/Cargo.toml",
      "Implementation/Cargo.lock",
      "Implementation/rust-toolchain.toml",
      "Implementation/src/lib.rs",
      "Implementation/src/tier_c.rs",
      "../../../../alloy-rlp/Cargo.toml",
      "../../../../alloy-rlp/crates/rlp/Cargo.toml",
      "../../../../alloy-rlp/crates/rlp/src/lib.rs",
      "../../../../alloy-rlp/crates/rlp/src/header.rs",
      "../../../../alloy-rlp/crates/rlp/src/error.rs",
      "../../../../alloy-rlp/crates/rlp/src/decode.rs",
      "../../../../alloy-rlp/crates/rlp/src/encode.rs"]
    outputs := #["Generated/AlloyRlpTierCPlacedObj.lean", "Generated/AlloyRlpTierCPlacedObj.bin"] },
  { name := "alloyRlpTierCHeap"
    config := "Implementation/tier-c-heap-translation.toml"
    inputs := #[
      "Implementation/tier-c-heap-translation.toml",
      "Implementation/build-heap.sh", "Implementation/common_bss.s",
      "Implementation/Cargo.toml", "Implementation/Cargo.lock",
      "Implementation/rust-toolchain.toml", "Implementation/src/lib.rs",
      "Implementation/src/tier_b.rs", "Implementation/src/tier_c_heap.rs",
      "../../../../alloy-rlp/Cargo.toml",
      "../../../../alloy-rlp/crates/rlp/Cargo.toml",
      "../../../../alloy-rlp/crates/rlp/src/lib.rs",
      "../../../../alloy-rlp/crates/rlp/src/header.rs",
      "../../../../alloy-rlp/crates/rlp/src/error.rs",
      "../../../../alloy-rlp/crates/rlp/src/decode.rs",
      "../../../../alloy-rlp/crates/rlp/src/encode.rs"]
    outputs := #["Generated/AlloyRlpTierCHeapPlacedObj.lean",
                 "Generated/AlloyRlpTierCHeapPlacedObj.bin"] }
]

def exportOutputs : Array String := exportTargetSpecs.foldl (fun acc s => acc ++ s.outputs) #[]

/-- The mutant dependencies and wrapper copies live outside this package. -/
def mutantExportSpecs (name : String) : Array ExportTargetSpec := #[
  { name := name.toLower
    config := "translation.toml"
    inputs := #["translation.toml"] ++
      (#["Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "src/lib.rs"].map
        (fun p => s!"../../../../../../mutants/{name}/Implementation/{p}")) ++
      (#["Cargo.toml", "crates/rlp/Cargo.toml", "crates/rlp/src/lib.rs",
          "crates/rlp/src/header.rs", "crates/rlp/src/decode.rs",
          "crates/rlp/src/encode.rs", "crates/rlp/src/error.rs"].map
        (fun p => s!"../../../../../../mutants/{name}/alloy-rlp/{p}"))
    outputs := #[s!"Generated/{name}PlacedObj.lean", s!"Generated/{name}PlacedObj.bin"] }
]

/-- Independently compiled mutation campaign; tracked sidecars support proof-only builds. -/
def additionalMutantNames : Array String := #[
  "LongLeadingZero",
  "LongShortSize",
  "PayloadBounds",
  "LengthWrap",
  "HeaderListFlag",
  "HeaderConsumed",
  "WrongError",
  "HeaderBoundary",
  "IntegerLeadingZero",
  "IntegerSingleByte",
  "IntegerZero",
  "IntegerOverflow",
  "IntegerEndian",
  "ExactTrailingArray",
  "ListAsString",
  "StringAsList",
  "PayloadConsumed",
  "EncodeZero",
  "EncodeNonminimal",
  "EncodeMiscount",
  "EncodeListFlag",
  "VecGrowthLoss"
]

def additionalMutantExportSpecs (name workRoot : String) : Array ExportTargetSpec := #[
  { name := name.toLower
    config := "translation.toml"
    inputs := #["translation.toml"] ++
      ((#["Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "src/lib.rs"] ++
        (if name == "VecGrowthLoss" then #["src/tier_c_heap.rs"] else #[]) ++
        (if name == "EncodeNonminimal" then #["build-memory.sh"] else #[])).map
          (fun p => s!"{workRoot}/{name}/Implementation/{p}")) ++
      (#["Cargo.toml", "crates/rlp/Cargo.toml", "crates/rlp/src/lib.rs",
          "crates/rlp/src/header.rs", "crates/rlp/src/decode.rs",
          "crates/rlp/src/encode.rs", "crates/rlp/src/error.rs"].map
        (fun p => s!"{workRoot}/{name}/alloy-rlp/{p}"))
    outputs := #[s!"Generated/{name}PlacedObj.lean", s!"Generated/{name}PlacedObj.bin"] }
]

package «casestudy-alloy-rlp» where
  version := v!"0.1.0"
  srcDir := "../.."
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`maxRecDepth, 200000⟩]

require prooflib from "../../ProofLib"
require «verified-libraries» from "../../VerifiedLibraries"
require «arm64-testing» from "../../Arm64/Testing"

target rustExports pkg : Array FilePath := Job.async do
  setTraceCaption "rustExports"
  -- Default: proof-only. Build against the committed, reviewed exports; no Rust
  -- toolchain or external mutant workspace is needed and no exporter runs.
  -- Set ALLOY_RLP_REGENERATE=true to re-run rust-obj2lean from source
  -- (see "Regenerate the exports" in README.md for the required layout).
  if (← IO.getEnv "ALLOY_RLP_REGENERATE") != some "true" ||
      (← IO.getEnv "ALLOY_RLP_PROOF_ONLY") == some "true" then
    let outputs := exportOutputs ++ ((#["Erigon", "Besu"] ++ additionalMutantNames).flatMap fun name =>
      #[s!"Mutants/{name}/Generated/{name}PlacedObj.lean",
        s!"Mutants/{name}/Generated/{name}PlacedObj.bin"])
    addTrace (← computeRelativeFilesTrace pkg.dir "reviewed exports" outputs)
    return outputs.map (fun p => pkg.dir / FilePath.mk p)
  -- Explicit view selection lets spec work preserve already audited exports.
  -- All sidecars remain traced below; omitted views must already exist.
  let selected ← IO.getEnv "ALLOY_RLP_EXPORT_TARGETS"
  let specs := match selected with
    | none => exportTargetSpecs
    | some names => exportTargetSpecs.filter (fun spec => (names.splitOn ",").contains spec.name)
  if specs.isEmpty then error "ALLOY_RLP_EXPORT_TARGETS selected no export views"
  let (depTrace, outFiles) ← ensureRustExports pkg.dir specs "rustExports" #["none"]
    (pkg.dir / ".." / "..") "Generated" "CaseStudies.AlloyRlp"
  addTrace depTrace
  let outTrace ← computeRelativeFilesTrace pkg.dir "outputs" exportOutputs
  addTrace outTrace
  let mut allFiles := outFiles
  let additionalWorkRoot :=
    (← IO.FS.readFile (pkg.dir / "mutation-campaign" / "mutants2" / "work-root.txt")).trimAscii.toString
  for name in #["Erigon", "Besu"] ++ additionalMutantNames do
    let dir := pkg.dir / "Mutants" / name
    let specs := if additionalMutantNames.contains name then
      additionalMutantExportSpecs name s!"../../{additionalWorkRoot}"
    else mutantExportSpecs name
    let (trace, files) ← ensureRustExports dir specs s!"rustExports{name}" #["none"]
      (pkg.dir / ".." / "..") "Generated" s!"CaseStudies.AlloyRlp.Mutants.{name}.Generated"
    addTrace trace
    let outputs := specs.foldl (fun acc s => acc ++ s.outputs) #[]
    addTrace (← computeRelativeFilesTrace dir s!"{name} outputs" outputs)
    allFiles := allFiles ++ files
  return allFiles

@[«module_facet»] def generatedInputFacet : ModuleFacetDecl :=
  mkGeneratedInputFacet `CaseStudies.AlloyRlp.Generated

lean_lib Generated where
  roots := #[]
  globs := #[.submodules `CaseStudies.AlloyRlp.Generated]

@[default_target]
lean_lib «CaseStudies.AlloyRlp» where
  roots := #[]
  globs := #[.one `CaseStudies.AlloyRlp.SpecExamples,
             .andSubmodules `CaseStudies.AlloyRlp.Spec,
             .submodules `CaseStudies.AlloyRlp.Proofs]

@[default_target]
lean_lib Testing where
  roots := #[]
  globs := #[.submodules `CaseStudies.AlloyRlp.Testing]

@[default_target]
lean_lib Theorems where
  roots := #[]
  globs := #[.andSubmodules `CaseStudies.AlloyRlp.Theorems]

@[default_target]
lean_lib Mutants where
  roots := #[]
  globs := #[.andSubmodules `CaseStudies.AlloyRlp.Mutants]

/-- Real-hardware ISA differential adapter; does not regenerate object exports. -/
lean_exe alloy_native_isa where
  root := `CaseStudies.AlloyRlp.Testing.NativeIsa
