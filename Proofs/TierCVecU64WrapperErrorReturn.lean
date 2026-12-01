module

public import CaseStudies.AlloyRlp.Proofs.TierCVecGrowthPure
public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorReturn
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Cleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

abbrev tierCU64ErrorTableSym :=
  "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec"

theorem nestedPurePC12_pairStep_0x9c [RlpTierCHeapPlaced] (b : BitVec 64)
    (X : String → Option (State → State)) (hb : b = nestedPl12.base)
    {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hpc : s.pc = b + 156#64) (hrun : s.status = .Running)
    (hnext : SepWP (nestedPurePC12.rebase b X) tgt
      ((s.writeReg64 (.gpr 8#5)
        (nestedPl12.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec")).setPC
          (b + 164#64)) P post oom) :
    SepWP (nestedPurePC12.rebase b X) tgt s P post oom := by
  subst b
  let r : RelocEntry :=
    { off := 156
      kind := .adrpHi21
      sym := "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec" }
  have ht : nestedLib12.text.target nestedPl12 r =
      nestedPl12.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec" := by
    simp [CodeBlock.target, CodeBlock.resolve, r, nestedLib12, alloyRlpTierCHeapMultiLib,
      MultiPlacedLib.blockLib, alloyRlpTierCHeapBlocks, lookup, addSignedAddr]
  refine CodeBlock.sepWP_relaxablePair nestedPlaceable12.text rfl rfl
    (by decide) (show nestedLib12.text.relocAt? 156 = some r by decide)
    (show (nestedLib12.text.wordAt 156).extractLsb' 0 5 = 8#5 by decide)
    (by decide) ?_ ?_ hpc hrun ?_
  · exact hookAtOff?_rebase_of_placeable (b := nestedPl12.base)
      nested12_code_eq nested12_tree_size nestedPlaceable12 (by decide)
  · exact hookAtOff?_rebase_of_placeable (b := nestedPl12.base)
      nested12_code_eq nested12_tree_size nestedPlaceable12 (by decide)
  · simpa only [ht] using hnext


@[simp, arm64_norm, wp_norm] theorem tierCU64_table_address [RlpTierCHeapPlaced] :
    nestedPl12.ρ tierCU64ErrorTableSym = nestedMpl.ρ tierCU64ErrorTableSym := by
  have h : lookupBlockSym tierCU64ErrorTableSym alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [nestedPl12, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

def tierCU64DataFrame (mpl : MultiPlacement) : SepProp :=
  sepAll ((alloyRlpTierCHeapMultiLib.data.filter fun d =>
    !heapAllocatorSymbols.contains d.sym && d.sym != tierCU64ErrorTableSym).map fun d =>
      if d.readOnly then pointsToBytesRO (mpl.ρ d.sym) (alloyRlpTierCHeapMultiLib.patchedData mpl d)
      else pointsToBytes (mpl.ρ d.sym) (alloyRlpTierCHeapMultiLib.patchedData mpl d))

theorem tierCU64_data (mpl : MultiPlacement) :
    tierCHeapLibraryData mpl =
      pointsToBytesRO (mpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
        tierCU64DataFrame mpl := by
  simp [tierCHeapLibraryData, tierCU64DataFrame, alloyRlpTierCHeapMultiLib,
    alloyRlpTierCHeapData, heapAllocatorSymbols, tierCU64ErrorTableSym, sepAll]
  ac_rfl

/-- After all actual frees, the real decoder selects the reviewed error code,
clears all four success fields and restores its full 112-byte frame and ABI.
No value is assumed for any scratch byte. -/
theorem pure_tierCVecU64_wrapper_error_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out : BitVec 64) (index : Nat) (hi : index < 10)
    (hpc : s0.pc = nestedPl12.base + 152#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = out) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 index)
    (hstable : heapU64FinishStable entry s0)
 :
    SepWP (nestedPurePC12.rebase nestedPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion s0.sp 64 ∗ tierCU64WrapperSaved s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4)
      (sepPost (fun sf => sf.readReg64 .x0 = BitVec.ofNat 64 (heapU8ErrorCode index) ∧
        sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 112 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := heapU8ErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4)) := by
  have ht : alloyRlpTierCHeapPlacedData4.length = 80 := by decide
  simp only [Reg.x19, Reg.x21] at hx19 hx21
  rcases hstable with ⟨h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide), memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold tierCU64WrapperSaved
  have h : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨
      index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h <;> subst index
  all_goals
    wp_steps
    rw [heap_record_error _ _ (heapU8ErrorCode_nonzero _ hi), memRegion_split s0.sp 64 48 (by decide)]
    unfold heapU8ErrorCode CalleeSavedPreserved MallocngProcPreserved
    rw [memRegion_split (s0.sp + 64#64) 8 40 (by decide),
      memRegion_split (s0.sp + 64#64 + 8#64) 8 32 (by decide),
      memRegion_split (s0.sp + 64#64 + 8#64 + 8#64) 8 24 (by decide),
      memRegion_split (s0.sp + 64#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (s0.sp + 64#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
    wp_done

end CaseStudies.AlloyRlp.Proofs
