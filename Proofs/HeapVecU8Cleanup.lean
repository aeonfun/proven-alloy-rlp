module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Return

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual ten-entry ABI error table, independently checked below. -/
def heapU8ErrorCode (index : Nat) : Nat :=
  [6, 3, 1, 2, 4, 7, 8, 9, 10, 11][index]?.getD 0

theorem heapU8ErrorCode_nonzero (index : Nat) (hi : index < 10) :
    heapU8ErrorCode index ≠ 0 := by
  have h : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨
      index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h <;> subst index <;> decide

def heapU8CleanupStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

theorem heapU8CleanupStable_trans {s0 sm sf : State}
    (hm : heapU8CleanupStable s0 sm) (hf : heapU8CleanupStable sm sf) :
    heapU8CleanupStable s0 sf := by
  unfold heapU8CleanupStable MallocngProcPreserved at *
  simp_all

theorem heapU8CleanupStable_of_item {s0 sf : State} (hs : heapU8ItemStable s0 sf) :
    heapU8CleanupStable s0 sf := by
  unfold heapU8CleanupStable heapU8ItemStable MallocngProcPreserved at *
  simp_all

@[simp, arm64_norm, wp_norm] theorem heapU8Free_call [RlpHeapPlaced] :
    heapPl12.base + 720#64 +
      (heapPl12.ρ "free" - heapPl12.base - 720#64) = heapMpl.base 43 := by
  have hl : lookupBlockSym "free" alloyRlpHeapMultiLib.blocks = some (43, 0) := by decide
  have ha : heapPl12.ρ "free" = heapMpl.base 43 := by
    simp [heapPl12, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Only the Vec's capacity and data words are needed at the free cutpoint;
the slow child's cursor scratch may already have been overwritten. -/
theorem heapVecU8_free_request [RlpHeapPlaced] (s0 : State)
    (data : BitVec 64) (capacity : Nat)
    (hp : 0 < capacity) (hc : capacity < 2^64)
    (hpc : s0.pc = heapPl12.base + 708#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapMpl.base 43) s0
      ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data))
      (sepPost (fun sf =>
        sf.readReg64 .x0 = data ∧ sf.readReg64 .lr = heapPl12.base + 724#64 ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ heapU8CleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data))) := by
  have hn : BitVec.ofNat 64 capacity ≠ 0#64 := by bv_arith
  unfold heapU8CleanupStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Error cleanup passes the allocation's original data pointer, never the
advanced input cursor, to the real stock free entry. Stops before free. -/
theorem heapVecU8_cleanup_request [RlpHeapPlaced] (s0 : State)
    (cursor data : BitVec 64) (capacity length remaining : Nat)
    (hp : 0 < capacity) (hc : capacity < 2^64)
    (hpc : s0.pc = heapPl12.base + 708#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapMpl.base 43) s0
      (heapU8LoopLocals s0.sp cursor data capacity length remaining)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = data ∧ sf.readReg64 .lr = heapPl12.base + 724#64 ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ heapU8CleanupStable s0 sf)
        (heapU8LoopLocals s0.sp cursor data capacity length remaining)) := by
  have hn : BitVec.ofNat 64 capacity ≠ 0#64 := by bv_arith
  unfold heapU8LoopLocals heapU8CleanupStable MallocngProcPreserved
  wp_steps
  wp_done

/-- A zero-capacity error must not call free on the typed dangling pointer. -/
theorem heapVecU8_cleanup_empty [RlpHeapPlaced] (s0 : State)
    (cursor data : BitVec 64) (length remaining : Nat)
    (hpc : s0.pc = heapPl12.base + 708#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 260#64) s0
      (heapU8LoopLocals s0.sp cursor data 0 length remaining)
      (sepPost (fun sf =>
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ heapU8CleanupStable s0 sf)
        (heapU8LoopLocals s0.sp cursor data 0 length remaining)) := by
  unfold heapU8LoopLocals heapU8CleanupStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Every table-selected error writes the exact cleared HeapOut and restores
all saved ABI registers and all 128 frame bytes. Allocator resources can be
framed: the epilogue itself neither allocates nor frees. -/
theorem heapVecU8_error_return [RlpHeapPlaced] (entry s0 : State)
    (out : BitVec 64) (index : Nat) (hi : index < 10)
    (hpc : s0.pc = heapPl12.base + 260#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx2 : s0.readReg64 .x2 = out)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 index)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion s0.sp 64 ∗ heapU8SavedRegs s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 (heapU8ErrorCode index) ∧
        sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf)
        (memRegion s0.sp 128 ∗
          pointsToBytes out ((heapRecord 0 0 { error := heapU8ErrorCode index }).map
            UInt8.toBitVec) ∗
          pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)) := by
  have ht := heap_table_length
  simp only [Reg.x2, Reg.x19, Reg.x25, Reg.x26, Reg.x27, Reg.x28]
    at hx2 hx19 hx25 hx26 hx27 hx28
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide),
      memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold heapU8SavedRegs
  have h : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨
      index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h <;> subst index
  all_goals
    wp_steps
    rw [heap_record_error _ _ (heapU8ErrorCode_nonzero _ hi),
      memRegion_split s0.sp 64 64 (by decide)]
    unfold heapU8ErrorCode CalleeSavedPreserved MallocngProcPreserved
    wp_done

/-- After the real free call returns, the decoder only restores the output
register and enters the same verified error epilogue. -/
theorem heapVecU8_cleanup_resume [RlpHeapPlaced] (s0 : State)
    (hpc : s0.pc = heapPl12.base + 724#64) (hrun : s0.status = .Running) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 260#64) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x2 = s0.readReg64 .x22 ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ heapU8CleanupStable s0 sf) emp) := by
  unfold heapU8CleanupStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Complete actual post-free continuation through RET, without assuming or
replacing the free call. The entry saved frame belongs to the original
decoder invocation, not to free. -/
theorem heapVecU8_cleanup_return [RlpHeapPlaced] (entry s0 : State)
    (out : BitVec 64) (index : Nat) (hi : index < 10)
    (hpc : s0.pc = heapPl12.base + 724#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx22 : s0.readReg64 .x22 = out)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 index)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion s0.sp 64 ∗ heapU8SavedRegs s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 (heapU8ErrorCode index) ∧
        sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf)
        (memRegion s0.sp 128 ∗
          pointsToBytes out ((heapRecord 0 0 { error := heapU8ErrorCode index }).map
            UInt8.toBitVec) ∗
          pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 260#64) hcl
  refine SepWP.bind_sepPost (heapVecU8_cleanup_resume s0 hpc hrun)
    (F := memRegion s0.sp 64 ∗ heapU8SavedRegs s0.sp entry ∗ memRegion out 40 ∗
      pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
    (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h2, h19, hstable⟩
  rcases hstable with ⟨hspm, h22, h25, h26, h27, h28, hvm, hproc⟩
  apply SepWP.done hpcm hrunm
  intro _
  refine SepWP.done_sepPost
    (heapVecU8_error_return entry sm out index hi hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) (h2.trans hx22)
      (h19.trans hx19) (h25.trans hx25) (h26.trans hx26)
      (h27.trans hx27) (h28.trans hx28) (hvm.trans hv))
    (F := emp) (by rw [hspm]; sep_frame) ?_ ?_
  · intro sf _ _ hf
    rcases hf with ⟨hret, hsp', hcs, hproc'⟩
    refine ⟨hret, by simpa only [hspm] using hsp', hcs, ?_⟩
    unfold MallocngProcPreserved at *
    simp_all
  · rw [hspm]
    sep_entail

/-- Literal zero is invalid even after earlier items have allocated/grown a
vector. No byte is appended and no cursor is advanced on this failure. -/
theorem heapVecU8_item_zero_error [RlpHeapPlaced] (s0 : State)
    (cursor data : BitVec 64) (capacity length : Nat) (rest : List UInt8)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 708#64) s0
      (heapU8LoopLocals s0.sp cursor data capacity length (0 :: rest).length ∗
        pointsToBytesRO cursor ((0 :: rest).map UInt8.toBitVec))
      (sepPost (fun sf =>
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ heapU8CleanupStable s0 sf)
        (heapU8LoopLocals s0.sp cursor data capacity length (0 :: rest).length ∗
          pointsToBytesRO cursor ((0 :: rest).map UInt8.toBitVec))) := by
  unfold heapU8LoopLocals heapU8CleanupStable MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  wp_done

/-- The Besu-class noncanonical item is rejected before pushing or advancing
the wire, including when a partially filled or full allocation exists. -/
theorem heapVecU8_item_besu_error [RlpHeapPlaced] (s0 : State)
    (cursor data : BitVec 64) (capacity length : Nat) (second : UInt8) (rest : List UInt8)
    (hs : second.toNat < 128) (hb : (129 :: second :: rest).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (129 :: second :: rest).length) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 708#64) s0
      (heapU8LoopLocals s0.sp cursor data capacity length (129 :: second :: rest).length ∗
        pointsToBytesRO cursor ((129 :: second :: rest).map UInt8.toBitVec))
      (sepPost (fun sf =>
        sf.readReg64 .x19 = 3#64 ∧ heapU8CleanupStable s0 sf)
        (heapU8LoopLocals s0.sp cursor data capacity length (129 :: second :: rest).length ∗
          pointsToBytesRO cursor ((129 :: second :: rest).map UInt8.toBitVec))) := by
  have hv : second.toBitVec.toNat = second.toNat := rfl
  have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = false := by bv_bits
  have htwo : BitVec.ofNat 64 (129 :: second :: rest).length ≠ 1#64 := by
    simp only [List.length_cons] at *; bv_arith
  simp only [Reg.x8] at hx8
  unfold heapU8LoopLocals heapU8CleanupStable MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
