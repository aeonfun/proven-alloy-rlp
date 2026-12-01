module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedPlaced
public import VerifiedLibraries.Mallocng.Proofs.PlacedFetchBase

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs

/-! ## A class-parametric relocation-step generator

`PlacedFetchBase`'s `gen_blk_reloc_steps` is the procedure that emits, for a `mallocng` code block,
the `pairStep`/`LDST`/`ADD` relocation step lemmas that the body proofs' `wp_steps` scripts consume
by name. It is not reusable here: its emitted statements are fixed to the ambient class
`MallocngMultiPlacement` and to the globally-scoped `mbase`, `msvc` and
`VerifiedLibraries.Mallocng.Proofs.blkPC0_<tag>` names.

This module is the same procedure with those made parameters: the class, the carried library
identifier, the base projection, and both generated-name prefixes. The proof bodies are unchanged,
because every `PlacedFetchBase` helper it calls (`VerifiedLibraries.Mallocng.Proofs.blk_wordAt`, `VerifiedLibraries.Mallocng.Proofs.blk_target_ext_zero`,
`ProofLib.GenPlacedFetches.relaxableAt_of_words`, `VerifiedLibraries.Mallocng.Proofs.sepWP_blk_relaxablePair`, `PlacedLib.fetch_rebase_*`) is
already library- and placement-generic.

The relocation list is read from the stock template for the same block index, which is sound
because the carried table's blocks at carried indices *are* the stock blocks. The instruction words
are read from the carried block's own generated `WordTree` through `VerifiedLibraries.Mallocng.Proofs.blk_wordAt`'s `rfl_kernel`
hypotheses, so any mismatch between the two is a proof failure rather than a silent assumption. -/

end CaseStudies.AlloyRlp.Proofs

public meta section

open Lean Elab Command Meta Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection

namespace CaseStudies.AlloyRlp.Proofs

/-- Relocation list of stock block `idx`, as `(off, kind, sym, addend, localSym)` tuples. The
carried table's block at a carried index is the stock block, so this is the carried block's own
relocation list. -/
def heapCarriedRelocs (idx : Nat) : MetaM (Array (Nat × Name × String × Int × Bool)) := do
  let blk := VerifiedLibraries.mallocngLib.blocks.getD idx { code := [] }
  return (blk.relocs.map fun r =>
    (r.off, VerifiedLibraries.Mallocng.Proofs.relocKindName r.kind, r.sym, r.addend, r.localSym)).toArray

/-- The instruction word at byte offset `off` of the named carried `WordTree`. -/
def heapCarriedTreeWord (treeName : Name) (off : Nat) :
    MetaM (Nat × Nat × Nat × Nat × UInt32) := do
  let treeVal ← ProofLib.GenDecodes.treeValueOf treeName
  let (b0, b1, b2, b3) ← ProofLib.GenDecodes.quadOfTreeVal treeVal off
  let w : UInt32 := UInt32.ofNat (b0 + 256 * (b1 + 256 * (b2 + 256 * b3)))
  return (b0, b1, b2, b3, w)

/-- `gen_carried_reloc_steps <pfx> <idx> <nwords>`: emit the relocation step lemmas for carried
block `idx`, with names `<pfx>PC<idx>_pairStep_0x<hex>` / `<pfx>PC0_<idx>_rebase_fetch_0x<hex>`,
statements in class `HeapAllocatorCarriedPlacement`, and base `<pfx>Mpl.base <idx>`. -/
elab "gen_carried_reloc_steps " pfx:ident idxStx:num nwStx:num : command => do
  let pfxStr := pfx.getId.toString
  let idx := idxStx.getNat
  let nwords := nwStx.getNat
  let mk (s : String) : Ident := mkIdentFrom pfx (Name.mkSimple s)
  -- `gen_block_fetches` uses the numeral's literal digits as the suffix (`0` -> `0`), so the
  -- generated names line up for every block index.
  let sfx := toString idx
  let tag := sfx
  let clsId := mkIdentFrom pfx `HeapAllocatorCarriedPlacement
  let mplId := mkIdentFrom pfx (Name.mkSimple s!"{pfxStr}Mpl")
  let baseId : TSyntax `term := ⟨← `(($mplId).base $idxStx)⟩
  let libId := mk s!"{pfxStr}Lib{tag}"
  let plId := mk s!"{pfxStr}Pl{tag}"
  let plbId := mk s!"{pfxStr}Placeable{tag}"
  let pcId := mk s!"{pfxStr}PC{tag}"
  let treeName := (← liftCoreM getCurrNamespace) ++ Name.mkSimple s!"{pfxStr}Tree{tag}"
  let codeEqId := mk s!"{pfxStr}{tag}_code_eq"
  let sizeEqId := mk s!"{pfxStr}{tag}_tree_size"
  let relocs ← liftTermElabM (heapCarriedRelocs idx)
  -- The carried declarations are generated inside the caller's namespace, which is the namespace
  -- the prefix identifier was elaborated in.
  let ns ← liftCoreM getCurrNamespace

  let mkWordStx (off : Nat) : CommandElabM (TSyntax `term × UInt32) := do
    let (b0, b1, b2, b3, w) ← liftTermElabM (heapCarriedTreeWord treeName off)
    let jL := Syntax.mkNumLit (toString (off / 4))
    let b0L := Syntax.mkNumLit (toString b0)
    let b1L := Syntax.mkNumLit (toString b1)
    let b2L := Syntax.mkNumLit (toString b2)
    let b3L := Syntax.mkNumLit (toString b3)
    let wL := Syntax.mkNumLit (toString w.toNat)
    let stx ← `(VerifiedLibraries.Mallocng.Proofs.blk_wordAt (lib := $libId) $codeEqId $sizeEqId (j := $jL)
      (b0 := BitVec.ofNat 8 $b0L) (b1 := BitVec.ofNat 8 $b1L)
      (b2 := BitVec.ofNat 8 $b2L) (b3 := BitVec.ofNat 8 $b3L)
      (w := BitVec.ofNat 32 $wL) rfl (by rfl_kernel) rfl)
    return (stx, w)

  let mut skipNextOff : Option Nat := none
  let mut relaxPairOffs : Array Nat := #[]
  -- A relaxed `ADRP`+`ADD` pair produced by `gen_placed_fetches` covers both its offsets.
  for (off, kn, _, _, _) in relocs do
    if kn == ``RelocKind.adrpHi21 &&
        (← getEnv).contains (ns ++ Name.mkSimple
          (s!"{pfxStr}PC{tag}_pairStep_0x" ++ VerifiedLibraries.Mallocng.Proofs.hexStrOf off)) then
      relaxPairOffs := relaxPairOffs.push off
  for (off, kn, sym, addend, locSym) in relocs do
    if skipNextOff == some off then
      skipNextOff := none
      continue
    let hex := VerifiedLibraries.Mallocng.Proofs.hexStrOf off
    let offLit := Syntax.mkNumLit (toString off)
    let r0Stx ← VerifiedLibraries.Mallocng.Proofs.mkRelocStx off kn sym addend locSym
    let (hw0Stx, w0) ← mkWordStx off

    if kn == ``RelocKind.adrpHi21 then
      let thmId := mk (s!"{pfxStr}PC{tag}_pairStep_0x{hex}")
      let already := (← getEnv).contains (ns ++ thmId.getId)
      -- A pre-existing pair step means `gen_placed_fetches` handled this `ADRP`; if the pair is
      -- relaxable it also covers the following `ADD`, so skip that offset here exactly as the
      -- upstream generator does.
      if already then
        let nextRel? := relocs.find? (·.1 == off + 4)
        let isRelaxable ← match nextRel? with
          | some (_, kn2, sym2, add2, _) =>
            if kn2 == ``RelocKind.addLo12 && sym2 == sym && add2 == addend then
              let rd := w0.toNat % 32
              let (_, _, _, _, w1) ← liftTermElabM (heapCarriedTreeWord treeName (off + 4))
              pure ((w0 &&& 0x9f000000) == 0x90000000 &&
                    (w1 &&& 0xffc00000) == 0x91000000 &&
                    (w1.toNat % 32) == rd && ((w1.toNat >>> 5) % 32) == rd && rd != 31)
            else pure false
          | none => pure false
        if isRelaxable then
          skipNextOff := some (off + 4)
          relaxPairOffs := relaxPairOffs.push off
      if !already then
        let nextRel? := relocs.find? (·.1 == off + 4)
        let rd := w0.toNat % 32
        let rdL := Syntax.mkNumLit (toString rd)
        let off4L := Syntax.mkNumLit (toString (off + 4))
        let bId := mkIdent `b
        let vStx ← VerifiedLibraries.Mallocng.Proofs.mkExtTargetStx plId sym addend
        let symLit := Syntax.mkStrLit sym
        let hTStx ← if addend == 0 then
          `(VerifiedLibraries.Mallocng.Proofs.blk_target_ext_zero (lib := $libId) (pl := $plId)
              (r := $r0Stx) (sym := $symLit) rfl (by rfl_kernel) rfl)
        else
          let kL := Syntax.mkNumLit (toString addend.toNat)
          `(VerifiedLibraries.Mallocng.Proofs.blk_target_ext_pos (lib := $libId) (pl := $plId)
              (r := $r0Stx) (sym := $symLit) (k := $kL) rfl (by rfl_kernel) rfl rfl)
        let hnrelStx ← match nextRel? with
          | none => `(VerifiedLibraries.Mallocng.Proofs.blk_relaxableAt_false_none
              (lib := $libId) (r1 := $r0Stx) (by rfl_kernel) (by rfl_kernel))
          | some (_, kn2, sym2, add2, loc2) => do
            let r1Stx ← VerifiedLibraries.Mallocng.Proofs.mkRelocStx (off + 4) kn2 sym2 add2 loc2
            let (hw1Stx, _) ← mkWordStx (off + 4)
            `(VerifiedLibraries.Mallocng.Proofs.blk_relaxableAt_false_some (lib := $libId)
                (r1 := $r0Stx) (r2 := $r1Stx) (by rfl_kernel) (by rfl_kernel)
                $hw0Stx $hw1Stx rfl)
        elabCommand (← `(
          theorem $thmId [$clsId] ($bId : BitVec 64)
              (X : String → Option (Arm64.State → Arm64.State))
              {tgt : BitVec 64} {s : Arm64.State} {P : SepProp}
              {post : Arm64.State → SepProp → Prop}
              {oom : Arm64.State → SepProp}
              (hb : $bId = $baseId)
              (hpc : s.pc = $bId + BitVec.ofNat 64 $offLit)
              (hrun : s.status = ExecStatus.Running)
              (hnext : SepWP (($pcId).rebase $bId X) tgt
                ((s.writeReg64 (.gpr (BitVec.ofNat 5 $rdL)) (pageOf $vStx)).setPC
                  ($bId + BitVec.ofNat 64 $off4L)) P post oom) :
              SepWP (($pcId).rebase $bId X) tgt s P post oom :=
            VerifiedLibraries.Mallocng.Proofs.sepWP_blk_adrpPlain $codeEqId $sizeEqId $plbId
              (r := $r0Stx) (by rfl_kernel) rfl $hnrelStx $hw0Stx rfl rfl (by decide) $hTStx rfl
              (by decide) hb hpc hrun hnext
        ))
      continue

    let scale? : Option Nat :=
      if kn == ``RelocKind.ldst8Lo12 then some 0
      else if kn == ``RelocKind.ldst16Lo12 then some 1
      else if kn == ``RelocKind.ldst32Lo12 then some 2
      else if kn == ``RelocKind.ldst64Lo12 then some 3
      else none
    if let some scale := scale? then
      let bId := mkIdent `b
      let vStx ← VerifiedLibraries.Mallocng.Proofs.mkExtTargetStx plId sym addend
      let symLit := Syntax.mkStrLit sym
      let hTStx ← if addend == 0 then
        `(VerifiedLibraries.Mallocng.Proofs.blk_target_ext_zero (lib := $libId) (pl := $plId) (r := $r0Stx) (sym := $symLit)
            rfl (by rfl_kernel) rfl)
      else
        let kL := Syntax.mkNumLit (toString addend.toNat)
        `(VerifiedLibraries.Mallocng.Proofs.blk_target_ext_pos (lib := $libId) (pl := $plId) (r := $r0Stx) (sym := $symLit)
            (k := $kL) rfl (by rfl_kernel) rfl rfl)
      let scaleL := Syntax.mkNumLit (toString scale)
      let opc := (w0.toNat >>> 22) % 4
      let rt := w0.toNat % 32
      let rn := (w0.toNat >>> 5) % 32
      let rtStx ← if rt == 31 then `(Reg.xzr) else
        let rtL := Syntax.mkNumLit (toString rt)
        `(Reg.gpr (BitVec.ofNat 5 $rtL))
      let rnStx ← if rn == 31 then `(Reg.sp) else
        let rnL := Syntax.mkNumLit (toString rn)
        `(Reg.gpr (BitVec.ofNat 5 $rnL))
      let addrStx ← `(AddrMode.Offset $rnStx (lo12Of $vStx))
      let szStx ← match scale with
        | 0 => `(MemWidth.B8)
        | 1 => `(MemWidth.H16)
        | 2 => `(MemWidth.W32)
        | _ => `(MemWidth.X64)
      let instStx ← match opc with
        | 0 => `(Instr.str $szStx $rtStx $addrStx)
        | 1 =>
          let rwStx ← if scale == 3 then `(RegWidth.W64) else `(RegWidth.W32)
          `(Instr.ldr $rwStx $szStx false $rtStx $addrStx)
        | 2 => `(Instr.ldr RegWidth.W64 $szStx true $rtStx $addrStx)
        | _ => `(Instr.ldr RegWidth.W32 $szStx true $rtStx $addrStx)
      let fetchId := mk (s!"{pfxStr}PC{tag}_rebase_fetch_0x{hex}")
      elabCommand (← `(
        set_option linter.literalFetch false in
        @[simp, arm64_norm]
        theorem $fetchId [$clsId] ($bId : BitVec 64)
            (X : String → Option (Arm64.State → Arm64.State)) :
            (($pcId).rebase $bId X).fetch ($bId + BitVec.ofNat 64 $offLit) = some $instStx :=
          PlacedLib.fetch_rebase_ldstLo12_of_placeable (r := $r0Stx) (scale := $scaleL)
            $plbId (by rfl_kernel) rfl
            (ProofLib.GenPlacedFetches.hookAtOff?_rebase_of_placeable (b := $bId) (X := X)
              $codeEqId $sizeEqId $plbId (by decide))
            $hw0Stx rfl rfl rfl $hTStx rfl
      ))
      continue

    if kn == ``RelocKind.addLo12 then
      let fetchName := ns ++ Name.mkSimple s!"{pfxStr}PC{tag}_rebase_fetch_0x{hex}"
      if (← getEnv).contains fetchName then
        continue
      let bId := mkIdent `b
      let vStx ← VerifiedLibraries.Mallocng.Proofs.mkExtTargetStx plId sym addend
      let symLit := Syntax.mkStrLit sym
      let hTStx ← if addend == 0 then
        `(VerifiedLibraries.Mallocng.Proofs.blk_target_ext_zero (lib := $libId) (pl := $plId) (r := $r0Stx) (sym := $symLit)
            rfl (by rfl_kernel) rfl)
      else
        let kL := Syntax.mkNumLit (toString addend.toNat)
        `(VerifiedLibraries.Mallocng.Proofs.blk_target_ext_pos (lib := $libId) (pl := $plId) (r := $r0Stx) (sym := $symLit)
            (k := $kL) rfl (by rfl_kernel) rfl rfl)
      let rd := w0.toNat % 32
      let rn := (w0.toNat >>> 5) % 32
      let rdStx ← if rd == 31 then `(Reg.sp) else
        let rdL := Syntax.mkNumLit (toString rd)
        `(Reg.gpr (BitVec.ofNat 5 $rdL))
      let rnStx ← if rn == 31 then `(Reg.sp) else
        let rnL := Syntax.mkNumLit (toString rn)
        `(Reg.gpr (BitVec.ofNat 5 $rnL))
      let hm4Stx ← if off < 4 then
        `(Or.inl (by decide))
      else match relocs.find? (·.1 == off - 4) with
        | none =>
          `(Or.inr (VerifiedLibraries.Mallocng.Proofs.blk_relaxableAt_false_first_none (lib := $libId) (by rfl_kernel)))
        | some (_, knP, symP, addP, locP) => do
          let rPStx ← VerifiedLibraries.Mallocng.Proofs.mkRelocStx (off - 4) knP symP addP locP
          if knP != ``RelocKind.adrpHi21 then
            `(Or.inr (CodeBlock.relaxableAt_false_of_kind (r := $rPStx) (by rfl_kernel) (by decide)))
          else
            let (hwPStx, _) ← mkWordStx (off - 4)
            `(Or.inr (VerifiedLibraries.Mallocng.Proofs.blk_relaxableAt_false_some (lib := $libId) (r1 := $rPStx) (r2 := $r0Stx)
                (by rfl_kernel) (by rfl_kernel) $hwPStx $hw0Stx rfl))
      let fetchId := mk (s!"{pfxStr}PC{tag}_rebase_fetch_0x{hex}")
      elabCommand (← `(
        set_option linter.literalFetch false in
        @[simp, arm64_norm]
        theorem $fetchId [$clsId] ($bId : BitVec 64)
            (X : String → Option (Arm64.State → Arm64.State)) :
            (($pcId).rebase $bId X).fetch ($bId + BitVec.ofNat 64 $offLit) =
              some (Instr.addSubImm .W64 .ADD $rdStx $rnStx ((lo12Of $vStx).truncate 12) false) :=
          VerifiedLibraries.Mallocng.Proofs.fetch_rebase_addLo12_of_placeable (r := $r0Stx) $plbId (by rfl_kernel) rfl
            $hm4Stx
            (ProofLib.GenPlacedFetches.hookAtOff?_rebase_of_placeable (b := $bId) (X := X)
              $codeEqId $sizeEqId $plbId (by decide))
            $hw0Stx rfl $hTStx rfl rfl
      ))
      continue

  -- Mirror `decl_core_block`'s per-block `ρ` bridge: upstream proofs rewrite `<blkPl>.ρ sym` to
  -- `mallocngLib.resolve mmpl sym`; the carried port needs the same bridge to `<pfx>Mpl.ρ`.
  -- `decl_core_block` marks each block's base projection as a `simp` / `wp_norm` rule, which is what
  -- discharges the `b = <blkPl>.base` side condition of every relocation step. `gen_block_fetches`
  -- emits the same lemma without attributes, so add them here.
  let baseId := mk s!"{pfxStr}Pl{tag}_base"
  elabCommand (← `(attribute [simp, arm64_norm, wp_norm] $baseId))

  -- The pair-step lemmas that `gen_placed_fetches` emits state their base side condition as
  -- `b = <blkPl>.base`, and `wp_steps`'s side-condition discharger compares that against the
  -- hypothesis at *reducible* transparency only. Upstream gets away with it because its `<blkPl>`
  -- is compared against `mbase` (an `abbrev` for `mmpl.base`), but here `blockPlacement` is a
  -- semireducible `def`, so the projection would stay stuck and `wp_steps` could never fire.
  -- Marking the per-block placement reducible lets the comparison see through it. The declarations
  -- are defined in this module (`gen_block_fetches` emits them), so the attribute is legal here.
  elabCommand (← `(attribute [reducible] $plId))

  let rhoId := mk s!"{pfxStr}Pl{tag}_rho_eq"
  unless (← getEnv).contains (ns ++ rhoId.getId) do
    let resId := mk s!"{pfxStr}resolve"
    elabCommand (← `(
      @[simp, arm64_norm, wp_norm] theorem $rhoId [$clsId] (s : String) :
          ($plId).ρ s = heapAllocatorCarried.resolve ($mplId) s := rfl
    ))

  let env ← getEnv
  for j in [:nwords] do
    let off := 4 * j
    let hex := VerifiedLibraries.Mallocng.Proofs.hexStrOf off
    let fetchNm := ns ++ Name.mkSimple s!"{pfxStr}PC{tag}_rebase_fetch_0x{hex}"
    let pairNm := ns ++ Name.mkSimple s!"{pfxStr}PC{tag}_pairStep_0x{hex}"
    -- `gen_placed_fetches` handles an `ADRP` site either as a `pairStep` (relaxable pair or plain)
    -- or as a `rebase_fetch`, and a relaxed pair's second word is covered by the pair's own step.
    -- So an offset is covered if it, its predecessor, or its sucessor carries an `ADRP`.
    let isAdrp (o : Nat) := relocs.any fun p => p.1 == o && p.2.1 == ``RelocKind.adrpHi21
    let coveredByPair := isAdrp off || (off >= 4 && isAdrp (off - 4)) || isAdrp (off + 4)
    if !env.contains fetchNm && !env.contains pairNm && !coveredByPair then
      logWarning m!"gen_carried_reloc_steps: block {tag} offset 0x{hex} has neither fetch nor pairStep"

end CaseStudies.AlloyRlp.Proofs

end
