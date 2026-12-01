module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Cleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] u8SlowTag

@[simp, arm64_norm, wp_norm] theorem heapU8ItemSlow_call [RlpHeapPlaced] :
    heapPl12.base + 460#64 +
      (heapPl12.ρ "alloy_rlp::decode::decode_integer_slow::<1>" -
        heapPl12.base - 460#64) = heapPl0.base := by
  have ha := heapU8Slow_address 12
  change heapPl12.ρ _ = _ at ha
  rw [ha]
  bv_arith

theorem heapU8ErrorCode_slow (bytes : List UInt8) (hf : U8Fallback bytes) :
    heapU8ErrorCode (u8SlowTag bytes) = scalarErrorCode (u8SlowTag bytes) := by
  have hb := (u8_fallback_model bytes hf).2
  have h : u8SlowTag bytes = 0 ∨ u8SlowTag bytes = 1 ∨ u8SlowTag bytes = 2 ∨
      u8SlowTag bytes = 3 ∨ u8SlowTag bytes = 4 ∨ u8SlowTag bytes = 5 ∨
      u8SlowTag bytes = 6 ∨ u8SlowTag bytes = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;>
    simp only [h, heapU8ErrorCode, scalarErrorCode] <;> decide

theorem heapU8ErrorCode_of_error (bytes : List UInt8) (e : DecodeError)
    (hf : U8Fallback bytes) (he : decodeUInt 1 bytes = .error e) :
    heapU8ErrorCode (u8SlowTag bytes) = e.code := by
  obtain ⟨⟨other, hother, hcode⟩, _⟩ := u8_fallback_model bytes hf
  change decodeUInt 1 bytes = .error other at hother
  rw [he] at hother
  have ho : e = other := Except.error.inj hother
  rw [ho, heapU8ErrorCode_slow bytes hf, hcode]

/-- Exhaustive classification derived from the reviewed scalar decoder.
Together with the three actual paths below, no erroneous child is omitted. -/
theorem heap_u8_error_cases (first : UInt8) (tail : List UInt8) (e : DecodeError)
    (he : decodeUInt 1 (first :: tail) = .error e) :
    U8Fallback (first :: tail) ∨
      (first = 0 ∧ e = .header .leadingZero) ∨
      (∃ second rest, first = 129 ∧ tail = second :: rest ∧ second.toNat < 128 ∧
        e = .header .nonCanonicalSingleByte) := by
  by_cases hf : U8Fallback (first :: tail)
  · exact Or.inl hf
  right
  have hnf : ¬(130 ≤ first.toNat ∨ first.toNat = 129 ∧ tail = []) := hf
  by_cases hz : first = 0
  · subst first
    have herr : e = .header .leadingZero := by
      simpa [decodeUInt, decodeBytes, decodeHeader, Except.mapError, Except.bind, Bind.bind]
        using he.symm
    exact Or.inl ⟨rfl, herr⟩
  right
  by_cases hl : first.toNat < 128
  · have hn : first.toNat ≠ 0 := fun h => hz (UInt8.toNat_inj.mp h)
    have hd := heapU8Wire_decode first tail
    simp only [heapU8Wire, hn, hl, ↓reduceIte, List.cons_append, List.nil_append] at hd
    rw [hd] at he
    contradiction
  by_cases h128 : first = 128
  · subst first
    have hd := heapU8Wire_decode 0 tail
    change decodeUInt 1 (128 :: tail) = .ok (0, 1) at hd
    rw [hd] at he
    contradiction
  have h129 : first.toNat = 129 := by
    have hn : first.toNat ≠ 128 := fun h => h128 (UInt8.toNat_inj.mp h)
    omega
  have hp : first = 129 := UInt8.toNat_inj.mp h129
  subst first
  cases tail with
  | nil => exact False.elim (hnf (Or.inr ⟨rfl, rfl⟩))
  | cons second rest =>
    by_cases hs : second.toNat < 128
    · have herr : e = .header .nonCanonicalSingleByte := by
        simpa [decodeUInt, decodeBytes, decodeHeader, hs,
          Except.mapError, Except.bind, Bind.bind] using he.symm
      exact ⟨second, rest, rfl, rfl, hs, herr⟩
    · have hn : second.toNat ≠ 0 := by omega
      have hd := heapU8Wire_decode second rest
      simp only [heapU8Wire, hn, hs, ↓reduceIte, List.cons_append, List.nil_append] at hd
      rw [hd] at he
      contradiction

theorem heapVecU8_fallback_enter [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (hf : U8Fallback (first :: tail)) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 452#64) s0
      (heapU8LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail))
      (sepPost (heapU8ItemStable s0)
        (heapU8LoopLocals s0.sp p data capacity length (first :: tail).length ∗
          inputBytes p (first :: tail))) := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hlo : 129 ≤ first.toNat := by rcases hf with hf | ⟨hf, _⟩ <;> omega
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hbyte : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hlow : BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) &&& 127#32 =
      BitVec.ofNat 32 (first.toNat - 128) := by bv_bits
  have hnz : BitVec.ofNat 32 (first.toNat - 128) ≠ 0#32 := by bv_arith
  simp only [Reg.x8] at hx8
  unfold heapU8LoopLocals heapU8ItemStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  rcases hf with hbig | ⟨hp, rfl⟩
  · have hne : BitVec.ofNat 32 (first.toNat - 128) ≠ 1#32 := by bv_arith
    wp_steps
    wp_done
  · have hone : BitVec.ofNat 32 (first.toNat - 128) = 1#32 := by bv_arith
    wp_steps
    wp_done

/-- The real outlined decoder is composed at its actual block-12 call site.
Every helper input is in the caller-derived error-only domain, so the
success/grow/push continuation cannot execute. This includes all long forms,
truncations, list children, and integer overflow after earlier allocations. -/
theorem heapVecU8_fallback_item [RlpHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (hf : U8Fallback bytes) (hb : bytes.length < 2^64)
    (hfit : p.toNat + bytes.length ≤ 2^64)
    (hpc : s0.pc = heapPl12.base + 452#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 708#64) s0
      (heapU8LoopLocals s0.sp p data capacity length bytes.length ∗
        inputBytes p bytes ∗ memRegion (s0.sp + 40#64) 16)
      (sepPost (fun sf =>
        sf.readReg64 .x19 = BitVec.ofNat 64 (u8SlowTag bytes) ∧
        sf.readReg64 .x2 = s0.readReg64 .x22 ∧ heapU8CleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 24#64) 32 ∗
          inputBytes p bytes)) := by
  have htag := (u8_fallback_model bytes hf).2
  have hsentinel : BitVec.ofNat 64 (u8SlowTag bytes) + 1#64 ≠ 0#64 := by bv_arith
  simp only [Reg.fp] at hfp
  unfold heapU8LoopLocals
  wp_cut_codeLoaded
  wp_steps
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro _
  wp_call (heapU8Slow_cross (heapPC12.rebase heapPl12.base (fun _ => none))
    (fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _) bytes)
    (p, s0.sp + 24#64, s0.sp + 40#64)
  wp_steps
  rw [memRegion_split (s0.sp + 24#64) 16 16 (by decide)]
  unfold heapU8CleanupStable MallocngProcPreserved
  wp_done

/-- Complete slow-child error path from the real item-loop entry, for
arbitrary current capacity/initialized length. No allocation-token or free
contract is assumed. The only remaining action is the shared cleanup path. -/
theorem heapVecU8_item_slow_error [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (hf : U8Fallback (first :: tail)) (hb : (first :: tail).length < 2^64)
    (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 708#64) s0
      (heapU8LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 16)
      (sepPost (fun sf =>
        sf.readReg64 .x19 = BitVec.ofNat 64 (u8SlowTag (first :: tail)) ∧
        sf.readReg64 .x2 = s0.readReg64 .x22 ∧ heapU8CleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 24#64) 32 ∗ inputBytes p (first :: tail))) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 452#64) hcl
  refine SepWP.bind_sepPost
    (heapVecU8_fallback_enter s0 first tail p data capacity length hf hb hpc hrun hsp hx8)
    (F := memRegion (s0.sp + 40#64) 16) (by sep_frame) ?_
  intro sm hpcm hrunm hstable
  have hspm := hstable.1
  have h22 := hstable.2.2.2.2.2.2.1
  have hfpm := hstable.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply SepWP.done hpcm hrunm
  intro hclm
  refine SepWP.done_sepPost
    (heapVecU8_fallback_item sm (first :: tail) p data capacity length hf hb hfit hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) hclm
      (by rw [hfpm, hspm]; exact hfp))
    (F := emp) (by rw [hspm]; sep_frame) ?_ ?_
  · intro sf _ _ hf
    exact ⟨hf.1, hf.2.1.trans h22,
      heapU8CleanupStable_trans (heapU8CleanupStable_of_item hstable) hf.2.2⟩
  · rw [hspm]
    sep_entail

theorem heapU8_error_locals (sp p data : BitVec 64) (capacity length remaining : Nat) :
    heapU8LoopLocals sp p data capacity length remaining ∗ memRegion (sp + 40#64) 16 ⊢
      (sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((sp + 8#64) ↦₆₄ data) ∗
        ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗ memRegion (sp + 24#64) 32 := by
  unfold heapU8LoopLocals
  rw [memRegion_split (sp + 24#64) 16 16 (by decide),
    memRegion_split (sp + 24#64) 8 8 (by decide)]
  sep_entail

/-- Every error of the reviewed child decoder follows one of the verified
machine paths to cleanup. Initial/final capacities, initialized prefixes and
caller allocations are unrestricted and can be framed. This theorem stops
before deallocation, not after an assumed allocator hook. -/
theorem heapVecU8_item_error [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 708#64) s0
      (heapU8LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 16)
      (sepPost (fun sf =>
        (∃ index : Nat, index < 10 ∧ heapU8ErrorCode index = e.code ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 index) ∧ heapU8CleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 24#64) 32 ∗ inputBytes p (first :: tail))) := by
  rcases heap_u8_error_cases first tail e he with hf | ⟨rfl, rfl⟩ |
      ⟨second, rest, rfl, rfl, hs, rfl⟩
  · refine SepWP.done_sepPost
      (heapVecU8_item_slow_error s0 first tail p data capacity length hf hb hfit hpc hrun
        hsp hcl hfp hx8) (F := emp) (by sep_frame) ?_ (by sep_entail)
    intro sf _ _ hp
    exact ⟨⟨u8SlowTag (first :: tail), by have := (u8_fallback_model _ hf).2; omega,
      heapU8ErrorCode_of_error _ e hf he, hp.1⟩, hp.2.2⟩
  · refine SepWP.done_sepPost
      (heapVecU8_item_zero_error s0 p data capacity length tail hpc hrun hsp)
      (F := memRegion (s0.sp + 40#64) 16)
      (by unfold inputBytes; sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact ⟨⟨1, by decide, rfl, hp.1.trans hx19⟩, hp.2⟩
    · unfold inputBytes
      have hm := sepConj_mono
        (heapU8_error_locals s0.sp p data capacity length (0 :: tail).length)
        (Entails.refl (pointsToBytesRO p ((0 :: tail).map UInt8.toBitVec)))
      exact Entails.trans (by sep_entail) (Entails.trans hm (by sep_entail))
  · refine SepWP.done_sepPost
      (heapVecU8_item_besu_error s0 p data capacity length second rest hs hb hpc hrun hsp hx8)
      (F := memRegion (s0.sp + 40#64) 16)
      (by unfold inputBytes; sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact ⟨⟨3, by decide, rfl, hp.1⟩, hp.2⟩
    · unfold inputBytes
      have hm := sepConj_mono
        (heapU8_error_locals s0.sp p data capacity length (129 :: second :: rest).length)
        (Entails.refl (pointsToBytesRO p ((129 :: second :: rest).map UInt8.toBitVec)))
      exact Entails.trans (by sep_entail) (Entails.trans hm (by sep_entail))

/-- All malformed-child paths with a live allocation reach the real stock
free entry with exactly the owned Vec data pointer. The scalar error index
survives, and no initialized prefix or allocation token is consumed early. -/
theorem heapVecU8_error_to_free [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hp : 0 < capacity) (hc : capacity < 2^64)
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapMpl.base 43) s0
      (heapU8LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 16)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = data ∧ sf.readReg64 .lr = heapPl12.base + 724#64 ∧
        (∃ index : Nat, index < 10 ∧ heapU8ErrorCode index = e.code ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 index) ∧ heapU8CleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 24#64) 32 ∗ inputBytes p (first :: tail))) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 708#64) hcl
  refine SepWP.bind_sepPost
    (heapVecU8_item_error s0 first tail p data capacity length e he hb hfit hpc hrun
      hsp hcl hfp hx8 hx19) (F := emp) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨⟨index, hi, hcode, h19⟩, hstable⟩
  have hspm := hstable.1
  apply SepWP.done hpcm hrunm
  intro _
  refine SepWP.done_sepPost
    (heapVecU8_free_request sm data capacity hp hc hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp))
    (F := ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
      memRegion (s0.sp + 24#64) 32 ∗ inputBytes p (first :: tail))
    (by rw [hspm]; sep_frame) ?_ ?_
  · intro sf _ _ hf
    exact ⟨hf.1, hf.2.1, ⟨index, hi, hcode, hf.2.2.1.trans h19⟩,
      heapU8CleanupStable_trans hstable hf.2.2.2⟩
  · rw [hspm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
