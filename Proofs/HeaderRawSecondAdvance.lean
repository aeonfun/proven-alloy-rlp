module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSecondHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

def rawSecondCallerStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
  sf.readReg64 .x1 = s0.readReg64 .x1 ∧ sf.readReg64 .x2 = s0.readReg64 .x2 ∧
  sf.readReg64 .x8 = s0.readReg64 .x8 ∧
  sf.readReg64 .x15 = s0.readReg64 .x15 ∧ sf.readReg64 .x16 = s0.readReg64 .x16 ∧
  sf.readReg64 .x23 = s0.readReg64 .x23 ∧
  sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
  sf.readReg64 .x29 = s0.readReg64 .x29 ∧ sf.readReg64 .lr = s0.readReg64 .lr ∧
  calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

theorem rawSecondHeaderStable_caller {s0 sf : State} (hs : rawSecondHeaderStable s0 sf) :
    rawSecondCallerStable s0 sf := by
  unfold rawSecondHeaderStable rawSecondCallerStable MallocngProcPreserved at *
  simp_all

theorem rawSecondCallerStable_trans {s0 sm sf : State}
    (h0 : rawSecondCallerStable s0 sm) (h1 : rawSecondCallerStable sm sf) :
    rawSecondCallerStable s0 sf := by
  unfold rawSecondCallerStable MallocngProcPreserved at *
  simp_all

def rawSecondLocals (fp : BitVec 64) (capacity written : Nat) : SepProp :=
  ((fp - 32#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
  ((fp - 16#64) ↦₆₄ BitVec.ofNat 64 written)

/-- Real second-pass descriptor push. The pre-counted remaining-item bound
provides `written < capacity`, excluding the actual grow_one call. -/
theorem raw_second_advance [RlpRawPlaced] (s0 : State) (n off len written capacity : Nat)
    (hb : n < 2^64) (hcap : capacity < 2^64)
    (hroom : written < capacity) (hfit : off + len ≤ n)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 n)
    (hx9 : s0.readReg64 .x9 = BitVec.ofNat 64 (n - off))
    (hx28 : s0.readReg64 .x28 = BitVec.ofNat 64 len)
    (hx25 : s0.readReg64 .x25 = s0.readReg64 .x19 + BitVec.ofNat 64 off)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 written)
    (hpc : s0.pc = rawPl16.base + 1488#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + (if n = off + len then 1696#64 else 1248#64))
      s0 (rawSecondLocals (s0.readReg64 .x29) capacity written ∗
        memRegion (s0.readReg64 .x8 + BitVec.ofNat 64 (16 * written)) 16)
      (sepPost (fun sf => rawSecondCallerStable s0 sf ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 (n - (off + len)) ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 + BitVec.ofNat 64 (off + len) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (written + 1))
        (rawSecondLocals (s0.readReg64 .x29) capacity (written + 1) ∗
          ((s0.readReg64 .x8 + BitVec.ofNat 64 (16 * written)) ↦₆₄ s0.readReg64 .x19) ∗
          ((s0.readReg64 .x8 + BitVec.ofNat 64 (16 * written) + 8#64) ↦₆₄ BitVec.ofNat 64 (off + len)))) := by
  have hsub : BitVec.ofNat 64 (n - off) - BitVec.ofNat 64 len =
      BitVec.ofNat 64 (n - (off + len)) := by bv_arith
  have hpanic : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 (n - (off + len))) = false := by bv_arith
  have hsize : BitVec.ofNat 64 n - BitVec.ofNat 64 (n - (off + len)) =
      BitVec.ofNat 64 (off + len) := by bv_arith
  have hnext : s0.readReg64 .x19 + BitVec.ofNat 64 off + BitVec.ofNat 64 len =
      s0.readReg64 .x19 + BitVec.ofNat 64 (off + len) := by bv_arith
  have hinc : BitVec.ofNat 64 written + 1#64 = BitVec.ofNat 64 (written + 1) := by bv_arith
  have hne : BitVec.ofNat 64 written ≠ BitVec.ofNat 64 capacity := by bv_arith
  have hslot : s0.readReg64 .x8 + (BitVec.ofNat 64 written <<< 4) =
      s0.readReg64 .x8 + BitVec.ofNat 64 (16 * written) := by bv_arith
  unfold rawSecondLocals
  wp_conv_pre => rw [memRegion_split (s0.readReg64 .x8 + BitVec.ofNat 64 (16 * written)) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  by_cases hz : n = off + len
  · have hzero : BitVec.ofNat 64 (n - (off + len)) = 0#64 := by bv_arith
    iterate 14 wp_step
    unfold sepPost rawSecondCallerStable MallocngProcPreserved
    simp only [hz, ↓reduceIte]
    wp_done
  · have hnz : BitVec.ofNat 64 (n - (off + len)) ≠ 0#64 := by bv_arith
    iterate 13 wp_step
    unfold sepPost rawSecondCallerStable MallocngProcPreserved
    simp only [hz, ↓reduceIte]
    wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
