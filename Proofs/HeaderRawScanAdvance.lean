module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanShort

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Caller state preserved by an entire first-pass iteration. -/
def rawScanCallerStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
  sf.readReg64 .x1 = s0.readReg64 .x1 ∧ sf.readReg64 .x2 = s0.readReg64 .x2 ∧
  sf.readReg64 .x10 = s0.readReg64 .x10 ∧
  sf.readReg64 .x11 = s0.readReg64 .x11 ∧ sf.readReg64 .x12 = s0.readReg64 .x12 ∧
  sf.readReg64 .x19 = s0.readReg64 .x19 ∧
  sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
  sf.readReg64 .x29 = s0.readReg64 .x29 ∧ sf.readReg64 .lr = s0.readReg64 .lr ∧
  sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
  sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
  sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
  calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

theorem rawScanStable_caller {s0 sf : State} (hs : rawScanStable s0 sf) :
    rawScanCallerStable s0 sf := by
  unfold rawScanStable rawScanCallerStable MallocngProcPreserved at *
  simp_all

theorem rawScanCallerStable_trans {s0 sm sf : State}
    (h0 : rawScanCallerStable s0 sm) (h1 : rawScanCallerStable sm sf) :
    rawScanCallerStable s0 sf := by
  unfold rawScanCallerStable MallocngProcPreserved at *
  simp_all

/-- Only the first 32 descriptors are written to the stack cache. -/
def rawScanSlot (s0 : State) (count : Nat) : SepProp :=
  if count < 32 then memRegion (s0.readReg64 .x10 + BitVec.ofNat 64 (16 * count)) 16 else emp

def rawScanSlotPost (s0 : State) (count size : Nat) : SepProp :=
  if count < 32 then
    ((s0.readReg64 .x10 + BitVec.ofNat 64 (16 * count)) ↦₆₄ s0.readReg64 .x13) ∗
    ((s0.readReg64 .x10 + BitVec.ofNat 64 (16 * count) + 8#64) ↦₆₄ BitVec.ofNat 64 size)
  else emp

def rawScanAdvancePost (s0 sf : State) (n off len count : Nat) (Q : SepProp) : Prop :=
  rawScanCallerStable s0 sf ∧
    sf.readReg64 .x8 = BitVec.ofNat 64 (n - (off + len)) ∧
    sf.readReg64 .x13 = s0.readReg64 .x13 + BitVec.ofNat 64 (off + len) ∧
    sf.readReg64 .x22 = BitVec.ofNat 64 (count + 1) ∧
    (Q ⊢ rawScanSlotPost s0 count (off + len))

/-- The real cache-store and count/back-edge block. The panic edge is excluded
by the already validated header size, rather than an extra machine premise. -/
theorem raw_scan_advance [RlpRawPlaced] (s0 : State) (n off len count : Nat)
    (hb : n < 2^64) (hc : count + 1 < 2^64)
    (hfit : off + len ≤ n)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 n)
    (hx9 : s0.readReg64 .x9 = BitVec.ofNat 64 (n - off))
    (hx14 : s0.readReg64 .x14 = BitVec.ofNat 64 len)
    (hx15 : s0.readReg64 .x15 = s0.readReg64 .x13 + BitVec.ofNat 64 off)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 count)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base + 836#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + (if n = off + len then 900#64 else 592#64))
      s0 (rawScanSlot s0 count) (fun sf => rawScanAdvancePost s0 sf n off len count) := by
  have hsub : BitVec.ofNat 64 (n - off) - BitVec.ofNat 64 len =
      BitVec.ofNat 64 (n - (off + len)) := by bv_arith
  have hpanic : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 (n - (off + len))) = false := by bv_arith
  have hsize : BitVec.ofNat 64 n - BitVec.ofNat 64 (n - (off + len)) =
      BitVec.ofNat 64 (off + len) := by bv_arith
  have hnext : s0.readReg64 .x13 + BitVec.ofNat 64 off + BitVec.ofNat 64 len =
      s0.readReg64 .x13 + BitVec.ofNat 64 (off + len) := by bv_arith
  have hinc : BitVec.ofNat 64 count + 1#64 = BitVec.ofNat 64 (count + 1) := by bv_arith
  by_cases hcache : count < 32
  · have hcmp : (31#64).ult (BitVec.ofNat 64 count) = false := by bv_arith
    have hslot : s0.readReg64 .x10 + (BitVec.ofNat 64 count <<< 4) =
        s0.readReg64 .x10 + BitVec.ofNat 64 (16 * count) := by bv_arith
    simp only [rawScanSlot, hcache, ↓reduceIte]
    wp_conv_pre => rw [memRegion_split (s0.readReg64 .x10 + BitVec.ofNat 64 (16 * count)) 8 8 (by decide)]
    simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
    repeat' (apply SepWP.exists_elim; intro)
    iterate 11 wp_step
    by_cases hz : n = off + len
    · have hzero : BitVec.ofNat 64 (n - (off + len)) = 0#64 := by bv_arith
      wp_step
      unfold rawScanAdvancePost rawScanCallerStable MallocngProcPreserved
      simp only [hz, ↓reduceIte, rawScanSlotPost, hcache]
      wp_done
    · have hnz : BitVec.ofNat 64 (n - (off + len)) ≠ 0#64 := by bv_arith
      wp_step
      unfold rawScanAdvancePost rawScanCallerStable MallocngProcPreserved
      simp only [hz, ↓reduceIte, rawScanSlotPost, hcache]
      wp_done
  · have hcmp : (31#64).ult (BitVec.ofNat 64 count) = true := by bv_arith
    simp only [rawScanSlot, hcache, ↓reduceIte]
    iterate 6 wp_step
    by_cases hz : n = off + len
    · have hzero : BitVec.ofNat 64 (n - (off + len)) = 0#64 := by bv_arith
      wp_step
      unfold rawScanAdvancePost rawScanCallerStable MallocngProcPreserved
      simp only [hz, ↓reduceIte, rawScanSlotPost, hcache]
      wp_done
    · have hnz : BitVec.ofNat 64 (n - (off + len)) ≠ 0#64 := by bv_arith
      wp_step
      unfold rawScanAdvancePost rawScanCallerStable MallocngProcPreserved
      simp only [hz, ↓reduceIte, rawScanSlotPost, hcache]
      wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
