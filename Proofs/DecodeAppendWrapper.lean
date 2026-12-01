module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPlaced
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendModel
public import CaseStudies.AlloyRlp.Proofs.Array20Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def appendRawVec (p data : BitVec 64) (capacity length : Nat) : SepProp :=
  (p ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((p + 8#64) ↦₆₄ data) ∗
    ((p + 16#64) ↦₆₄ BitVec.ofNat 64 length)

def appendWrapperSaved (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 64#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((sp + 72#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 80#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 88#64) ↦₆₄ entry.readReg64 .x19)

/-- Actual wrapper entry, up to its call to decode_append. Entry consumed and
error words are arbitrary; the three vector words are copied to Rust's layout. -/
theorem appendWrapper_enter [RlpTierCHeapPlaced] (s0 : State)
    (p out data oldConsumed oldError : BitVec 64) (capacity length total : Nat)
    (hpc : s0.pc = tchPl11.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 total) (hx2 : s0.readReg64 .x2 = out) :
    SepWP (tchPC11.rebase tchPl11.base (fun _ => none)) tchPl0.base s0
      ((out ↦₆₄ data) ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
        ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((out + 24#64) ↦₆₄ oldConsumed) ∗ ((out + 32#64) ↦₆₄ oldError) ∗
        memRegion (s0.sp - 96#64) 96)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 96#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
        sf.readReg64 .x0 = s0.sp - 56#64 ∧ sf.readReg64 .x1 = s0.sp - 72#64 ∧
        sf.readReg64 .x2 = s0.sp - 96#64 ∧ sf.readReg64 .x19 = out ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 total ∧
        sf.readReg64 .lr = tchPl11.base + 60#64 ∧
        MallocngProcPreserved s0 sf)
        ((out ↦₆₄ data) ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((out + 24#64) ↦₆₄ oldConsumed) ∗ ((out + 32#64) ↦₆₄ oldError) ∗
          appendRawVec (s0.sp - 96#64) data capacity length ∗
          ((s0.sp - 72#64) ↦₆₄ p) ∗
          ((s0.sp - 64#64) ↦₆₄ BitVec.ofNat 64 total) ∗
          memRegion (s0.sp - 56#64) 24 ∗ appendWrapperSaved (s0.sp - 96#64) s0)) := by
  simp only [Reg.x0, Reg.x1, Reg.x2] at hx0 hx1 hx2
  have hcall : tchPl11.base + 56#64 +
      (tchPl11.ρ "alloy_rlp::decode::decode_append::<u64>" - tchPl11.base - 56#64) =
        tchPl0.base := by
    have ha := decodeAppend_address 11
    change tchPl11.ρ _ = _ at ha
    rw [ha]; bv_arith
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold appendRawVec appendWrapperSaved MallocngProcPreserved
  wp_done

/-- Actual wrapper stores and RET. The two vector words loaded through q0
are split back into the reviewed C record; the original pointer and all
capacity bytes can remain in the frame throughout. -/
theorem appendWrapper_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out data : BitVec 64) (capacity length consumed error : Nat)
    (hpc : s0.pc = tchPl11.base + 216#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 error)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 consumed)
    (hx19 : s0.readReg64 .x19 = out)
    (hcs : ∀ r ∈ ([.x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] : List Reg),
      s0.readReg64 r = entry.readReg64 r)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (tchPC11.rebase tchPl11.base (fun _ => none)) (entry.readReg64 .lr) s0
      (appendRawVec s0.sp data capacity length ∗ memRegion (s0.sp + 24#64) 40 ∗
        appendWrapperSaved s0.sp entry ∗ memRegion out 40)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 error ∧ sf.sp = s0.sp + 96#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 96 ∗
          (out ↦₆₄ data) ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((out + 24#64) ↦₆₄ BitVec.ofNat 64 consumed) ∗
          ((out + 32#64) ↦₆₄ BitVec.ofNat 64 error))) := by
  have h21 := hcs .x21 (by simp)
  have h22 := hcs .x22 (by simp)
  have h23 := hcs .x23 (by simp)
  have h24 := hcs .x24 (by simp)
  have h25 := hcs .x25 (by simp)
  have h26 := hcs .x26 (by simp)
  have h27 := hcs .x27 (by simp)
  have h28 := hcs .x28 (by simp)
  simp only [Reg.x0, Reg.x8, Reg.x19] at hx0 hx8 hx19
  unfold appendRawVec appendWrapperSaved
  wp_conv_pre => rw [memRegion_split out 8 32 (by decide),
    memRegion_split (out + 8#64) 8 24 (by decide),
    memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  rw [memRegion_split s0.sp 8 88 (by decide),
    memRegion_split (s0.sp + 8#64) 8 80 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64) 8 72 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64) 40 32 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 40#64) 8 24 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 40#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 40#64 + 8#64 + 8#64) 8 8 (by decide)]
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
