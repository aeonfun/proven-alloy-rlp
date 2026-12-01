module

public import CaseStudies.AlloyRlp.Proofs.HeapEncodeU64Placed
public import CaseStudies.AlloyRlp.Proofs.HeapModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

def heapE64Saved (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 16#64) ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 24#64) ↦₆₄ entry.readReg64 .lr) ∗
  ((sp + 32#64) ↦₆₄ entry.readReg64 .x24) ∗ ((sp + 40#64) ↦₆₄ entry.readReg64 .x23) ∗
  ((sp + 48#64) ↦₆₄ entry.readReg64 .x22) ∗ ((sp + 56#64) ↦₆₄ entry.readReg64 .x21) ∗
  ((sp + 64#64) ↦₆₄ entry.readReg64 .x20) ∗ ((sp + 72#64) ↦₆₄ entry.readReg64 .x19)

def heapE64Stable (entry sf : State) : Prop :=
  sf.readReg64 .x25 = entry.readReg64 .x25 ∧ sf.readReg64 .x26 = entry.readReg64 .x26 ∧
  sf.readReg64 .x27 = entry.readReg64 .x27 ∧ sf.readReg64 .x28 = entry.readReg64 .x28 ∧
  calleeSavedVRegs sf = calleeSavedVRegs entry ∧ MallocngProcPreserved entry sf

theorem heapE64_length_bounds (value : BitVec 64) :
    0 < u64Length value.toNat ∧ u64Length value.toNat ≤ 9 := by
  by_cases hs : value.toNat < 128
  · rw [u64Length_short _ hs]; omega
  · rw [u64Length_long value (by omega)]
    have hz : value.toNat ≠ 0 := by omega
    have hl := (Nat.log2_lt hz).2 value.isLt
    omega

theorem heapEncodeU64_pure_marker [RlpHeapPlaced] :
    subroutine_ok (heapPurePC14.rebase heapPl14.base (fun _ => none)) (heapMpl.base 63)
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl heapU8MarkerSpec) := by
  exact heapU8Svc_subroutine_of_block noSyscalls (j := 63) (by decide)
    heapVecU8_pure_alloc_marker_ok
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl

/-- The complete real allocation prefix, including the compiler marker's BL/RET.
The request is the canonical wire length for every u64. -/
theorem heapEncodeU64_pure_enter [RlpHeapPlaced] (s0 : State) (value out : BitVec 64)
    (hpc : s0.pc = heapPl14.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = value)
    (hx1 : s0.readReg64 .x1 = out)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    SepWP (heapPurePC14.rebase heapPl14.base (fun _ => none)) (heapMpl.base 44) s0
      (memRegion (s0.sp - 80#64) 80)
      (sepPost (fun sf => sf.sp = s0.sp - 80#64 ∧
        sf.readReg64 .lr = heapPl14.base + 68#64 ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (u64Length value.toNat) ∧
        sf.readReg64 .x19 = out ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 (u64Length value.toNat) ∧
        sf.readReg64 .x22 = value ∧
        sf.readReg64 .x23 = 9#64 - (value.clz >>> 3) ∧
        sf.readReg64 .x24 = value.clz >>> 3 ∧ heapE64Stable s0 sf)
        (memRegion (s0.sp - 80#64) 16 ∗ heapE64Saved (s0.sp - 80#64) s0)) := by
  have hmarker : heapPl14.base + 56#64 +
      (heapMpl.base 63 - heapPl14.base - 56#64) = heapMpl.base 63 := by bv_lin
  have hmalloc : heapPl14.base + 64#64 +
      (heapMpl.base 44 - heapPl14.base - 64#64) = heapMpl.base 44 := by bv_lin
  have hlen : (if (128#64).ule value = true then 9#64 - (value.clz >>> 3) else 1#64) =
      BitVec.ofNat 64 (u64Length value.toNat) := by
    by_cases hs : value.toNat < 128
    · rw [u64Length_short _ hs]
      have hc : (128#64).ule value = false := by bv_arith
      simp [hc]
    · rw [u64Length_long value (by omega), clz_bytes value (by omega)]
      have hc : (128#64).ule value = true := by bv_arith
      have hl := (Nat.log2_lt (show value.toNat ≠ 0 by omega)).2 value.isLt
      simp only [hc, ↓reduceIte]
      bv_arith
  unfold heapE64Saved heapE64Stable MallocngProcPreserved
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  apply SepWP.done (by wp_norm_lhs) (by wp_norm_lhs)
  intro hcl_m
  wp_call heapEncodeU64_pure_marker ()
  wp_steps
  repeat' (wp_step; wp_steps)
  wp_done

theorem heapE64_record (out data : BitVec 64) (value : BitVec 64) :
    pointsToBytes out ((heapRecord data.toNat (u64Length value.toNat)
      (encodeU64VecResult value.toNat)).map UInt8.toBitVec) =
      (out ↦₆₄ data) ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 (u64Length value.toNat)) ∗
      ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (u64Length value.toNat)) ∗
      ((out + 24#64) ↦₆₄ 0#64) ∗ ((out + 32#64) ↦₆₄ 0#64) := by
  simp only [encodeU64VecResult, heapByteResult, encodeU64Vec, heapRecord, ↓reduceIte,
    List.map_append, pointsToBytes_append, List.length_append, List.length_map, wordLE_length]
  simp only [wordLE_bytes, ← pointsTo64_eq_pointsToBytes, BitVec.ofNat_toNat, Nat.reduceAdd, BitVec.setWidth_eq]
  ac_rfl

/-- All post-allocation instructions through RET. The null/panic branch is
excluded by the reviewed malloc postcondition, and the wire bytes are exact. -/
theorem heapEncodeU64_pure_tail [RlpHeapPlaced] (entry s0 : State)
    (value out data : BitVec 64) (hne : data ≠ 0#64)
    (hpc : s0.pc = heapPl14.base + 68#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 (u64Length value.toNat))
    (hx22 : s0.readReg64 .x22 = value)
    (hx23 : s0.readReg64 .x23 = 9#64 - (value.clz >>> 3))
    (hx24 : s0.readReg64 .x24 = value.clz >>> 3)
    (hstable : heapE64Stable entry s0)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    SepWP (heapPurePC14.rebase heapPl14.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion data (u64Length value.toNat) ∗ memRegion out 40 ∗
        memRegion s0.sp 16 ∗ heapE64Saved s0.sp entry)
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 80#64 ∧
        CalleeSavedPreserved entry sf ∧ sf.tpidrEl0 = s0.tpidrEl0 ∧
        sf.sigActions = s0.sigActions)
        (pointsToBytes data ((encodeU64 value.toNat).map UInt8.toBitVec) ∗
          pointsToBytes out ((heapRecord data.toNat (u64Length value.toNat)
            (encodeU64VecResult value.toNat)).map UInt8.toBitVec) ∗ memRegion s0.sp 80)) := by
  rcases hstable with ⟨h25, h26, h27, h28, hv, hp⟩
  unfold heapE64Saved CalleeSavedPreserved
  rw [heapE64_record]
  by_cases hs : value.toNat < 128
  · have hlength := u64Length_short value.toNat hs
    rw [hlength] at hx20 ⊢
    rw [encodeU64_short value.toNat hs]
    by_cases hz : value = 0#64
    · subst value
      try simp only [BitVec.reduceToNat, ↓reduceIte, List.map_cons, List.map_nil,
        pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
      wp_steps
      repeat' (wp_step; wp_steps)
      rw [memRegion_split s0.sp 16 64 (by decide)]
      wp_done
    · have hn : value.toNat ≠ 0 := by intro h; apply hz; exact BitVec.eq_of_toNat_eq h
      simp only [hn, ↓reduceIte, List.map_cons, List.map_nil,
        pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, encode_byte_ofNat]
      wp_steps
      repeat' (wp_step; wp_steps)
      rw [memRegion_split s0.sp 16 64 (by decide)]
      wp_done
  · have hn : value.toNat ≠ 0 := by omega
    have hl : value.toNat.log2 < 64 := (Nat.log2_lt hn).2 value.isLt
    let k := 7 - value.toNat.log2 / 8
    have hk : k ≤ 7 := by omega
    have hshift : value.clz >>> 3 = BitVec.ofNat 64 k := clz_bytes value hn
    have hlength : u64Length value.toNat = 9 - k := by
      rw [u64Length_long value (by omega)]
      dsimp only [k]; omega
    have hwidth : value.toNat.log2 / 8 + 1 = 8 - k := by dsimp only [k]; omega
    have hsrclen : (unpack64 (rev64 value)).length = 8 := rfl
    have hdl : ((unpack64 (rev64 value)).drop k).length = 8 - k := by
      rw [List.length_drop, hsrclen]
    rw [hlength] at hx20 ⊢
    rw [hshift] at hx23 hx24
    wp_conv_pre => rw [memRegion_split' (n := 1) (k := 8 - k) (by omega) rfl (by omega)]
    wp_cut_codeLoaded
    wp_steps
    repeat' (wp_step; wp_steps)
    apply SepWP.done (by wp_norm_lhs) (by wp_norm_lhs)
    intro hcl_m
    have hsource := pointsToBytes_take_drop (s0.sp + 8#64) k (unpack64 (rev64 value))
      (by rw [hsrclen]; omega)
    wp_conv_pre => rw [pointsTo64_eq_pointsToBytes (s0.sp + 8#64) (rev64 value), hsource]
    wp_call heapEncodeU64_pure_memcpy
      (data + 1#64, s0.sp + 8#64 + BitVec.ofNat 64 k, (unpack64 (rev64 value)).drop k)
    simp only [StdStartup.StdStatePreserved, arm64_norm, wp_norm] at hpost
    rcases hpost with ⟨hfs, htrace, htp, hsig, hbrk, hstart, hphys, hperm⟩
    wp_steps
    repeat' (wp_step; wp_steps)
    apply SepWP.bytes_join (s0.sp + 8#64) (s0.sp + 8#64 + BitVec.ofNat 64 k)
      (unpack64 (rev64 value))
      (xs := (unpack64 (rev64 value)).take k) (ys := (unpack64 (rev64 value)).drop k)
      (hb := by simp only [List.length_take, hsrclen]; congr 2; omega)
      (heq := List.take_append_drop k (unpack64 (rev64 value)))
    apply SepWP.bytes_memRegion (s0.sp + 8#64) 8 (hn := hsrclen)
    wp_conv_pre => simp only [u64_encode_prefix k hk]
    rw [encodeU64_long_bytes value (by omega), hwidth]
    simp only [pointsToBytes_cons]
    rw [memRegion_split s0.sp 8 72 (by decide), memRegion_split (s0.sp + 8#64) 8 64 (by decide)]
    wp_done

end CaseStudies.AlloyRlp.Proofs
