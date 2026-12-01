module

public import CaseStudies.AlloyRlp.Proofs.NestedChildErrorReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Registers at the actual nonallocating header-error return entry. -/
def nestedChildHeaderFailRegs (entry sf : State) (out code : BitVec 64) : Prop :=
  sf.sp = entry.sp - 128#64 ∧ sf.readReg64 .x0 = out ∧ sf.readReg64 .x8 = code ∧
    sf.readReg64 .x23 = entry.readReg64 .x23 ∧
    sf.readReg64 .x24 = entry.readReg64 .x24 ∧
    sf.readReg64 .x25 = entry.readReg64 .x25 ∧
    sf.readReg64 .x26 = entry.readReg64 .x26 ∧
    sf.readReg64 .x27 = entry.readReg64 .x27 ∧
    sf.readReg64 .x28 = entry.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs entry ∧ MallocngProcPreserved entry sf

/-- Header failures may advance the private borrowed cursor before failing.
The caller retains its entire slice descriptor and every original byte. -/
def nestedChildHeaderFailMemory (entry : State) (bytes : List UInt8)
    (p out slice : BitVec 64) : SepProp :=
  inputBytes p bytes ∗ memRegion (entry.sp - 128#64) 80 ∗
    nestedChildSaved (entry.sp - 128#64) entry ∗ memRegion out 32 ∗ memRegion slice 16

/-- Compose a checked parser prefix with every actual Rust error-result store,
unaligned scratch transfer, saved-register restoration and RET. This is only
an internal sequencing rule; each caller supplies a proved machine prefix. -/
theorem pure_nestedChild_header_fail_complete [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p out slice code : BitVec 64)
    (hsp : s0.spAligned = true)
    (hp : SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + 284#64) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length))
      (sepPost (fun sf => nestedChildHeaderFailRegs s0 sf out code)
        (nestedChildHeaderFailMemory s0 bytes p out slice))) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out code ∗ memRegion slice 16)) := by
  refine SepWP.bind_sepPost hp (F := emp) (by rw [sepConj_emp]; exact Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hspm, h0m, h8m, h23m, h24m, h25m, h26m, h27m, h28m, hvecm, hprocm⟩
  unfold nestedChildHeaderFailMemory
  rw [memRegion_split (s0.sp - 128#64) 40 40 (by decide),
    show s0.sp - 128#64 + 40#64 = s0.sp - 88#64 by bv_arith,
    memRegion_split (s0.sp - 88#64) 15 25 (by decide),
    show s0.sp - 88#64 + 15#64 = s0.sp - 73#64 by bv_arith,
    memRegion_eq_exists_bytes (s0.sp - 88#64) 15 (by decide)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro scratch
  apply SepWP.weaken_pre (P' := ⌜scratch.length = 15⌝ ∗
    (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 40 ∗
      pointsToBytes (s0.sp - 88#64) scratch ∗ memRegion (s0.sp - 73#64) 25 ∗
      nestedChildSaved (s0.sp - 128#64) s0 ∗ memRegion out 32 ∗ memRegion slice 16))
    (by sep_entail) ?_
  apply SepWP.pure_elim
  intro hs
  have hr := pure_nestedChild_error_return s0 sm out code scratch hs hpcm hrunm
    (by unfold State.spAligned at *; rw [hspm]; bv_arith) h0m h8m
    h23m h24m h25m h26m h27m h28m hvecm
  refine SepWP.done_sepPost hr (F := inputBytes p bytes ∗ memRegion slice 16) ?_ ?_ ?_
  · rw [hspm]
    have h40 : s0.sp - 128#64 + 40#64 = s0.sp - 88#64 := by bv_arith
    have h55 : s0.sp - 128#64 + 55#64 = s0.sp - 73#64 := by bv_arith
    rw [h40, h55]
    sep_entail
  · intro sf _ _ hret
    rcases hret with ⟨hspf, hcsf, hprocf⟩
    refine ⟨by rw [hspm] at hspf; simpa only [BitVec.sub_add_cancel] using hspf, hcsf, ?_⟩
    unfold MallocngProcPreserved at *
    simp_all
  · rw [hspm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
