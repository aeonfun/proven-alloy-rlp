module

public import CaseStudies.AlloyRlp.Proofs.TierCHeapPlaced
public import CaseStudies.AlloyRlp.Proofs.ListModel
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64FinishGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches nested 17 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 57 rebase rho sub [0 → 224]

def tierCWordLengthCharSyms := sym_chars_of% nestedProg17
theorem tierCWordLengthSyms_eq : nestedLib17.text.symbols = toStringSymbols tierCWordLengthCharSyms := rfl
theorem tierCWordLengthSyms_fresh : allFreshCharSymbols tierCWordLengthCharSyms = true := by decide
gen_placed_fnOffs nestedPC17 nestedLib17 tierCWordLengthCharSyms tierCWordLengthSyms_eq tierCWordLengthSyms_fresh

def tierCWordLengthSaved (sp : BitVec 64) (entry : State) : SepProp :=
  (sp ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 8#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 16#64) ↦₆₄ entry.readReg64 .x22) ∗ ((sp + 24#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 32#64) ↦₆₄ entry.readReg64 .x20) ∗ ((sp + 40#64) ↦₆₄ entry.readReg64 .x19)

def tierCWordLengthStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .lr = s0.readReg64 .lr ∧
    sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x1 = s0.readReg64 .x1 ∧
    sf.readReg64 .x2 = s0.readReg64 .x2 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
    heapU64FinishStable s0 sf

theorem tierCWordLengthStable_trans {s0 sm sf : State}
    (hm : tierCWordLengthStable s0 sm) (hf : tierCWordLengthStable sm sf) :
    tierCWordLengthStable s0 sf := by
  unfold tierCWordLengthStable heapU64FinishStable MallocngProcPreserved at *
  simp_all

theorem u64Slice_cons_rw (p : BitVec 64) (v : BitVec 64) (vs : List (BitVec 64)) :
    pointsToBytes p ((u64Slice (v :: vs)).map UInt8.toBitVec) =
      (p ↦₆₄ v) ∗ pointsToBytes (p + 8#64) ((u64Slice vs).map UInt8.toBitVec) := by
  rw [u64Slice_cons_bytes, pointsToBytes_append, unpack64_length,
    ← pointsTo64_eq_pointsToBytes]

/-- The actual CLZ loop sums canonical u64 encoded lengths in the owned
input copy. It preserves its writable contents and the surrounding heap frame. -/
theorem tierCVecU64_length_step [RlpTierCHeapPlaced] (s0 : State)
    (v : BitVec 64) (vs : List (BitVec 64)) (p : BitVec 64) (acc : Nat)
    (hb : 8 * (v :: vs).length < 2^64)
    (hpc : s0.pc = nestedPl17.base + 108#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = 9#64) (hx9 : s0.readReg64 .x9 = p)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (8 * (v :: vs).length))
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 acc) :
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none))
      (nestedPl17.base + (if vs = [] then 140#64 else 108#64)) s0
      (p ↦₆₄ v)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = 9#64 ∧ sf.readReg64 .x9 = p + 8#64 ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (8 * vs.length) ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (acc + u64Length v.toNat) ∧
        tierCWordLengthStable s0 sf) (p ↦₆₄ v)) := by
  have hcount : BitVec.ofNat 64 (8 * (v :: vs).length) - 8#64 =
      BitVec.ofNat 64 (8 * vs.length) := by simp only [List.length_cons]; bv_arith
  have hadd : BitVec.ofNat 64 (u64Length v.toNat) + BitVec.ofNat 64 acc =
      BitVec.ofNat 64 (acc + u64Length v.toNat) := by bv_arith
  simp only [Reg.x8, Reg.x9, Reg.x19, Reg.x21] at hx8 hx9 hx19 hx21
  unfold tierCWordLengthStable heapU64FinishStable MallocngProcPreserved
  by_cases ht : vs = []
  · subst vs
    simp only [List.length_nil, List.length_cons, ↓reduceIte, Nat.mul_zero] at *
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 (8 * vs.length) ≠ 0#64 := by
      have hpos : 0 < vs.length := List.length_pos_iff.mpr ht
      simp only [List.length_cons] at hb
      bv_arith
    simp only [ht, ↓reduceIte]
    wp_steps
    wp_done

theorem tierCVecU64_length_loop [RlpTierCHeapPlaced] (s0 : State)
    (values : List (BitVec 64)) (p : BitVec 64) (acc : Nat)
    (hne : values ≠ []) (hb : 8 * values.length < 2^64)
    (hpc : s0.pc = nestedPl17.base + 108#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = 9#64) (hx9 : s0.readReg64 .x9 = p)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (8 * values.length))
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 acc) :
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (nestedPl17.base + 140#64) s0
      (pointsToBytes p ((u64Slice values).map UInt8.toBitVec))
      (sepPost (fun sf =>
        sf.readReg64 .x8 = 9#64 ∧ sf.readReg64 .x9 = p + BitVec.ofNat 64 (8 * values.length) ∧
        sf.readReg64 .x19 = 0#64 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (acc + u64PayloadLength values) ∧
        tierCWordLengthStable s0 sf)
        (pointsToBytes p ((u64Slice values).map UInt8.toBitVec))) := by
  induction values generalizing s0 p acc with
  | nil => exact False.elim (hne rfl)
  | cons v vs ih =>
    rw [u64Slice_cons_rw]
    have hstep := tierCVecU64_length_step s0 v vs p acc hb hpc hrun hx8 hx9 hx19 hx21
    by_cases ht : vs = []
    · subst vs
      simpa only [List.length_nil, List.length_cons, Nat.mul_zero, Nat.mul_one,
        u64PayloadLength_cons, u64PayloadLength_nil, Nat.add_zero,
        u64Slice, List.map_nil, List.flatten_nil, pointsToBytes_nil, sepConj_emp,
        Nat.reduceAdd, Nat.reduceMul, ↓reduceIte] using hstep
    · simp only [ht, ↓reduceIte] at hstep
      apply SepWP.seq (SepWP.frame_sepPost hstep
        (F := pointsToBytes (p + 8#64) ((u64Slice vs).map UInt8.toBitVec)))
      intro sm Q hpcm hrunm hm
      rcases hm with ⟨⟨h8m, h9m, h19m, h21m, hstablem⟩, hQ⟩
      have hbt : 8 * vs.length < 2^64 := by simp only [List.length_cons] at hb; omega
      have hloop := ih sm (p + 8#64) (acc + u64Length v.toNat) ht hbt hpcm hrunm
        h8m h9m h19m h21m
      refine SepWP.done_sepPost hloop (F := p ↦₆₄ v) ?_ ?_ ?_
      · exact Entails.trans hQ (by sep_entail)
      · intro sf _ _ hf
        rcases hf with ⟨h8f, h9f, h19f, h21f, hstablef⟩
        have hcursor : p + 8#64 + BitVec.ofNat 64 (8 * vs.length) =
            p + BitVec.ofNat 64 (8 * (v :: vs).length) := by
          simp only [List.length_cons]; bv_arith
        have hsum : (acc + u64Length v.toNat) + u64PayloadLength vs =
            acc + u64PayloadLength (v :: vs) := by rw [u64PayloadLength_cons]; omega
        exact ⟨h8f, h9f.trans hcursor, h19f, by simpa only [hsum] using h21f,
          tierCWordLengthStable_trans hstablem hstablef⟩
      · sep_entail

/-- The actual post-free epilogue computes the enclosing list header length
and restores the complete saved frame and ABI. -/
theorem tierCVecU64_length_return [RlpTierCHeapPlaced] (entry s0 : State)
    (payload : Nat) (hb : payload < 2^64)
    (hpc : s0.pc = nestedPl17.base + 152#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 payload)
    (hx23 : s0.readReg64 .x23 = entry.readReg64 .x23)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (entry.readReg64 .lr) s0
      (tierCWordLengthSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) ∧
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 48)) := by
  have hvnat : (BitVec.ofNat 64 payload).toNat = payload := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hsum : BitVec.ofNat 64 (headerLength ⟨true, payload⟩) + BitVec.ofNat 64 payload =
      BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) := by bv_arith
  simp only [Reg.x21, Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28]
    at hx21 hx23 hx24 hx25 hx26 hx27 hx28
  unfold tierCWordLengthSaved
  wp_steps
  rw [memRegion_split s0.sp 8 40 (by decide),
    memRegion_split (s0.sp + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
