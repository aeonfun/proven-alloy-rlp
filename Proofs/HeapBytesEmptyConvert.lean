module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesConvert

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches heap 23 alloyRlpHeapMultiLib RlpHeapPlaced 35 rebase rho sub [0 → 136]
def heapBytesStaticVecCharSyms := sym_chars_of% heapProg23
theorem heapBytesStaticVecSyms_eq :
    heapLib23.text.symbols = toStringSymbols heapBytesStaticVecCharSyms := rfl
theorem heapBytesStaticVecSyms_fresh : allFreshCharSymbols heapBytesStaticVecCharSyms = true := by decide
gen_placed_fnOffs heapPC23 heapLib23 heapBytesStaticVecCharSyms
  heapBytesStaticVecSyms_eq heapBytesStaticVecSyms_fresh

/- The complete empty conversion chain is proved with the no-syscall handler.
`heap_pure_empty_lift` later transports the whole decoder execution to the
standard handler and supplies exact mapping preservation. -/
def heapEmptyPC23 [RlpHeapPlaced] : Program := heapPC23.withSvc noSyscalls
def heapEmptyPC38 [RlpHeapPlaced] : Program := heapPC38.withSvc noSyscalls
def heapEmptyPC39 [RlpHeapPlaced] : Program := heapPC39.withSvc noSyscalls

gen_placed_fnOffs heapEmptyPC23 heapLib23 heapBytesStaticVecCharSyms
  heapBytesStaticVecSyms_eq heapBytesStaticVecSyms_fresh
gen_placed_fnOffs heapEmptyPC38 heapLib38 heapBytesVecFromCharSyms
  heapBytesVecFromSyms_eq heapBytesVecFromSyms_fresh
gen_placed_fnOffs heapEmptyPC39 heapLib39 heapBytesIntoVecCharSyms
  heapBytesIntoVecSyms_eq heapBytesIntoVecSyms_fresh

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (block, count) in #[(23, 35), (38, 63), (39, 4)] do
    for suffix in #["base"] ++ (List.range count).toArray.map
        (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
      let oldName := ns ++ Name.mkSimple ("heapPC" ++ toString block ++ "_rebase_fetch_" ++ suffix)
      let newName := ns ++ Name.mkSimple ("heapEmptyPC" ++ toString block ++ "_rebase_fetch_" ++ suffix)
      if !((← getEnv).contains oldName) then continue
      liftTermElabM do
        let ci ← getConstInfo oldName
        forallTelescope ci.type fun xs ty => do
          let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
          let hsvc ← mkAppM ``ProofLib.fetch_withSvc #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
          let prf ← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst oldName) xs]
          let val ← mkLambdaFVars xs prf
          addDecl (.thmDecl { name := newName, levelParams := [], type := ← inferType val, value := val })

@[simp, arm64_norm, wp_norm] theorem heapBytes_static_table_address [RlpHeapPlaced] :
    heapPl38.ρ "bytes:.rodata..Lanon.4" = heapMpl.ρ "bytes:.rodata..Lanon.4" := by
  have h : lookupBlockSym "bytes:.rodata..Lanon.4" alloyRlpHeapMultiLib.blocks = none := by decide
  simp [heapPl38, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

theorem heapEmptyPC38_pairStep_0xb0 [RlpHeapPlaced] (b : BitVec 64)
    (X : String → Option (State → State)) (hb : b = heapPl38.base)
    {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hpc : s.pc = b + 176#64) (hrun : s.status = .Running)
    (hnext : SepWP (heapEmptyPC38.rebase b X) tgt
      ((s.writeReg64 (.gpr 8#5) (heapPl38.ρ "bytes:.rodata..Lanon.4")).setPC
        (b + 184#64)) P post oom) :
    SepWP (heapEmptyPC38.rebase b X) tgt s P post oom := by
  subst b
  let r : RelocEntry := { off := 176, kind := .adrpHi21, sym := "bytes:.rodata..Lanon.4" }
  have ht : heapLib38.text.target heapPl38 r = heapPl38.ρ "bytes:.rodata..Lanon.4" := by
    simp [CodeBlock.target, CodeBlock.resolve, r, heapLib38, alloyRlpHeapMultiLib,
      MultiPlacedLib.blockLib, alloyRlpHeapBlocks, lookup, addSignedAddr]
  refine CodeBlock.sepWP_relaxablePair heapPlaceable38.text rfl rfl
    (by decide) (show heapLib38.text.relocAt? 176 = some r by decide)
    (show (heapLib38.text.wordAt 176).extractLsb' 0 5 = 8#5 by decide)
    (by decide) ?_ ?_ hpc hrun ?_
  · exact hookAtOff?_rebase_of_placeable (b := heapPl38.base)
      heap38_code_eq heap38_tree_size heapPlaceable38 (by decide)
  · exact hookAtOff?_rebase_of_placeable (b := heapPl38.base)
      heap38_code_eq heap38_tree_size heapPlaceable38 (by decide)
  · simpa only [ht] using hnext

def heapBytesFromEmptyVecSpec (mpl : MultiPlacement) (src dst : BitVec 64) : Spec Unit where
  pre := fun _ s =>
    ⌜s.readReg64 .x0 = src ∧ s.readReg64 .x8 = dst⌝ ∗
    (src ↦₆₄ 0#64) ∗ ((src + 8#64) ↦₆₄ 1#64) ∗ ((src + 16#64) ↦₆₄ 0#64) ∗
    memRegion dst 32 ∗ memRegion (s.sp - 48#64) 48
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf⌝ ∗
    (src ↦₆₄ 0#64) ∗ ((src + 8#64) ↦₆₄ 1#64) ∗ ((src + 16#64) ↦₆₄ 0#64) ∗
    (dst ↦₆₄ mpl.ρ "bytes:.rodata..Lanon.4") ∗
    ((dst + 8#64) ↦₆₄ 1#64) ∗ ((dst + 16#64) ↦₆₄ 0#64) ∗
    ((dst + 24#64) ↦₆₄ 0#64) ∗ memRegion (s0.sp - 48#64) 48

/-- Empty Vec becomes static empty Bytes without an allocation. -/
theorem heapBytes_fromEmptyVec [RlpHeapPlaced] (src dst : BitVec 64) :
    subroutine_ok (heapEmptyPC38.rebase heapPl38.base (fun _ => none))
      ((heapEmptyPC38.rebase heapPl38.base (fun _ => none)).fnAddr
        "<bytes::bytes::Bytes as core::convert::From<alloc::vec::Vec<u8>>>::from")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapBytesFromEmptyVecSpec heapMpl src dst)) := by
  wp_entry
  wp_conv_pre =>
    rw [memRegion_split dst 8 24 (by decide),
      memRegion_split (dst + 8#64) 8 16 (by decide),
      memRegion_split (dst + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold MallocngProcPreserved
  rw [memRegion_split_sub s0.sp 48 8 40,
    memRegion_split_sub s0.sp 40 8 32, memRegion_split_sub s0.sp 32 8 24,
    memRegion_split_sub s0.sp 24 8 16, memRegion_split_sub s0.sp 16 8 8]
  wp_done

def heapBytesStaticEmptyVecSpec (dst : BitVec 64) : Spec Unit where
  pre := fun _ s => ⌜s.readReg64 .x2 = 0#64 ∧ s.readReg64 .x8 = dst⌝ ∗
    memRegion dst 24 ∗ memRegion (s.sp - 48#64) 48
  post := fun _ s0 sf => ⌜MallocngProcPreserved s0 sf⌝ ∗
    (dst ↦₆₄ 0#64) ∗ ((dst + 8#64) ↦₆₄ 1#64) ∗ ((dst + 16#64) ↦₆₄ 0#64) ∗
    memRegion (s0.sp - 48#64) 48

/-- The actual static vtable arm returns an empty Vec and never calls malloc. -/
theorem heapBytes_staticEmptyVec [RlpHeapPlaced] (dst : BitVec 64) :
    subroutine_ok (heapEmptyPC23.rebase heapPl23.base (fun _ => none))
      ((heapEmptyPC23.rebase heapPl23.base (fun _ => none)).fnAddr "bytes::bytes::static_to_vec")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapBytesStaticEmptyVecSpec dst)) := by
  wp_entry
  wp_conv_pre =>
    rw [memRegion_split dst 8 16 (by decide), memRegion_split (dst + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold MallocngProcPreserved
  rw [memRegion_split_sub s0.sp 48 8 40,
    memRegion_split_sub s0.sp 40 8 32, memRegion_split_sub s0.sp 32 8 24,
    memRegion_split_sub s0.sp 24 8 16, memRegion_split_sub s0.sp 16 8 8]
  wp_done

def heapBytesIntoEmptyVecSpec (src dst table entry : BitVec 64) : Spec Unit where
  pre := fun _ s => ⌜s.readReg64 .x0 = src ∧ s.readReg64 .x8 = dst⌝ ∗
    (src ↦₆₄ table) ∗ ((src + 8#64) ↦₆₄ 1#64) ∗ ((src + 16#64) ↦₆₄ 0#64) ∗
    ((src + 24#64) ↦₆₄ 0#64) ∗ pointsTo64RO (table + 8#64) entry ∗
    memRegion dst 24 ∗ memRegion (s.sp - 48#64) 48
  post := fun _ s0 sf => ⌜MallocngProcPreserved s0 sf⌝ ∗
    (src ↦₆₄ table) ∗ ((src + 8#64) ↦₆₄ 1#64) ∗ ((src + 16#64) ↦₆₄ 0#64) ∗
    ((src + 24#64) ↦₆₄ 0#64) ∗ pointsTo64RO (table + 8#64) entry ∗
    (dst ↦₆₄ 0#64) ∗ ((dst + 8#64) ↦₆₄ 1#64) ∗ ((dst + 16#64) ↦₆₄ 0#64) ∗
    memRegion (s0.sp - 48#64) 48

theorem heapBytes_intoEmptyVec [RlpHeapPlaced] (src dst table : BitVec 64) :
    subroutine_ok (heapEmptyPC39.rebase heapPl39.base (fun _ => none))
      ((heapEmptyPC39.rebase heapPl39.base (fun _ => none)).fnAddr
        "<alloc::vec::Vec<u8> as core::convert::From<bytes::bytes::Bytes>>::from")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapBytesIntoEmptyVecSpec src dst table heapPl23.base)) := by
  wp_entry
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m
  have hcross := MultiPlacedLib.subroutine_ok_of_block_hooks (j := 23) (by decide)
    (heapBytes_staticEmptyVec dst)
    (P := heapEmptyPC39.rebase heapPl39.base (fun _ => none))
    (by
      intro pc
      rw [MultiPlacedLib.externAt?_blockProgram_none]
      change none = ((heapPC39.rebase heapPl39.base (fun _ => none)).withSvc noSyscalls).externAt? pc
      rw [externAt?_withSvc]
      exact (PlacedLib.externAt?_program_rebase_none _ _ _ _).symm)
  wp_call hcross ()
  unfold MallocngProcPreserved at *
  wp_done

end CaseStudies.AlloyRlp.Proofs
