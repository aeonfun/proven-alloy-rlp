module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64ScalarErrors

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] u8SlowTag

@[simp, arm64_norm, wp_norm] theorem heapU64ItemSlow_call [RlpHeapPlaced] :
    heapPl11.base + 524#64 +
      (heapPl11.ρ "alloy_rlp::decode::decode_integer_slow::<8>" -
        heapPl11.base - 524#64) = heapPl1.base := by
  have ha := heapU64Slow_address 11
  change heapPl11.ρ _ = _ at ha
  rw [ha]
  bv_arith

/-- The caller's actual fallback guard reaches the real outlined call site.
Neither a failed decoder nor a runtime hook is assumed here. -/
theorem heapVecU64_fallback_enter [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (hf : ScalarFallback 8 (first :: tail)) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length) :
    SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 516#64) s0
      (heapU64LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail))
      (sepPost (heapU64ItemStable s0)
        (heapU64LoopLocals s0.sp p data capacity length (first :: tail).length ∗
          inputBytes p (first :: tail))) := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hlo : 129 ≤ first.toNat := by unfold ScalarFallback at hf; omega
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hbyte : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hlow : BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) &&& 127#32 =
      BitVec.ofNat 32 (first.toNat - 128) := by bv_bits
  have hnz : BitVec.ofNat 32 (first.toNat - 128) ≠ 0#32 := by bv_arith
  have hlow64 : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  simp only [Reg.x8] at hx8
  unfold heapU64LoopLocals heapU64ItemStable MallocngProcPreserved inputBytes
  simp only [List.map_cons, pointsToBytesRO_cons]
  rcases hf with hbig | ⟨_, hsmall, htrunc⟩
  · have hgt : (8#32).ult (BitVec.ofNat 32 (first.toNat - 128)) = true := by bv_arith
    have hgtActual : (8#64).ult (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = true := by
      rw [hlow64]; bv_arith
    wp_steps
    wp_done
  · have hgt : (8#32).ult (BitVec.ofNat 32 (first.toNat - 128)) = false := by bv_arith
    have hfit : (BitVec.ofNat 64 (first :: tail).length).ule
        (BitVec.ofNat 64 (first.toNat - 128)) = true := by
      simp only [List.length_cons] at *; bv_arith
    have hgtActual : (8#64).ult (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = false := by
      rw [hlow64]; bv_arith
    have hfitActual : (BitVec.ofNat 64 (first :: tail).length).ule
        (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = true := by
      rw [hlow64]; exact hfit
    wp_steps
    wp_done

/-- The real slow decoder's verified error paths, including long headers,
truncations, list children and integer overflow, execute inside the caller.
The helper owns and returns its actual 32-byte stack frame. -/
theorem heapVecU64_fallback_item [RlpHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (hf : ScalarFallback 8 bytes) (hb : bytes.length < 2^64)
    (hfit : p.toNat + bytes.length ≤ 2^64) (hsps : 32 ≤ s0.sp.toNat)
    (hpc : s0.pc = heapPl11.base + 516#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64) :
    SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 268#64) s0
      (heapU64LoopLocals s0.sp p data capacity length bytes.length ∗ inputBytes p bytes ∗
        memRegion (s0.sp + 40#64) 16 ∗ memRegion (s0.sp - 32#64) 32)
      (sepPost (fun sf => sf.readReg64 .x20 = BitVec.ofNat 64 (u8SlowTag bytes) ∧
          heapU64CleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 24#64) 32 ∗ inputBytes p bytes ∗
          memRegion (s0.sp - 32#64) 32)) := by
  have htag := (scalar_fallback_model 8 (by decide) bytes hf).2
  have hsentinel : BitVec.ofNat 64 (u8SlowTag bytes) + 1#64 ≠ 0#64 := by bv_arith
  simp only [Reg.fp] at hfp
  unfold heapU64LoopLocals
  wp_cut_codeLoaded
  wp_steps
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro _
  wp_call (heapU64Slow_cross (heapPurePC11.rebase heapPl11.base (fun _ => none))
    (fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _) bytes)
    ⟨p, s0.sp + 24#64, s0.sp + 40#64, s0.sp⟩
  wp_steps
  rw [memRegion_split (s0.sp + 24#64) 16 16 (by decide)]
  unfold heapU64CleanupStable MallocngProcPreserved
  wp_done

theorem heapU64CleanupStable_of_item {s0 sf : State} (hs : heapU64ItemStable s0 sf) :
    heapU64CleanupStable s0 sf := by
  unfold heapU64CleanupStable heapU64ItemStable MallocngProcPreserved at *
  simp_all

/-- Complete outlined-child failure from the ordinary item entry to cleanup. -/
theorem heapVecU64_item_slow_error [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (hf : ScalarFallback 8 (first :: tail)) (hb : (first :: tail).length < 2^64)
    (hfit : p.toNat + (first :: tail).length ≤ 2^64) (hsps : 32 ≤ s0.sp.toNat)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length) :
    SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 268#64) s0
      (heapU64LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 16 ∗
        memRegion (s0.sp - 32#64) 32)
      (sepPost (fun sf =>
        sf.readReg64 .x20 = BitVec.ofNat 64 (u8SlowTag (first :: tail)) ∧
          heapU64CleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 24#64) 32 ∗ inputBytes p (first :: tail) ∗
          memRegion (s0.sp - 32#64) 32)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl11.base + 516#64) hcl
  refine SepWP.bind_sepPost
    (heapVecU64_fallback_enter s0 first tail p data capacity length hf hb hpc hrun hsp hx8)
    (F := memRegion (s0.sp + 40#64) 16 ∗ memRegion (s0.sp - 32#64) 32) (by sep_frame) ?_
  intro sm hpcm hrunm hstable
  have hspm := hstable.1
  have hfpm := hstable.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply SepWP.done hpcm hrunm
  intro hclm
  refine SepWP.done_sepPost
    (heapVecU64_fallback_item sm (first :: tail) p data capacity length hf hb hfit
      (by rw [hspm]; exact hsps) hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) hclm
      (by rw [hfpm, hspm]; exact hfp))
    (F := emp) (by rw [hspm]; sep_frame) ?_ ?_
  · intro sf _ _ hf
    exact ⟨hf.1, heapU64CleanupStable_trans (heapU64CleanupStable_of_item hstable) hf.2⟩
  · rw [hspm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
