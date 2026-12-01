module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootSequence

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Complete actual root-group context preparation: bounce update, sequence
increment or wrap, all32 unmap-history zero stores, and the optional usage
load. The original extracted core frame stays owned for later group reseal. -/
theorem raw_slot_root_context [RlpRawPlaced] (s0 : State) (sc : Nat)
    (usage : List (BitVec 64)) (unmap bounces : List (BitVec 8)) (seq : BitVec 8)
    (F : SepProp) (hsc : sc < 48) (hUse : usage.length = 48)
    (hUnmap : unmap.length = 32) (hBounces : bounces.length = 32)
    (hBnc : ∀ b ∈ bounces, b.toNat ≤ 150)
    (hpc : s0.pc = rawPl26.base + allocSlotOff_root) (hrun : s0.status = .Running)
    (hx22 : s0.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_bounces_cap) s0
      (((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ unmap ∗
       ((rawAllocatorAddrs rawMpl).ctx + 880#64) ↦ₛ bounces ∗
       ((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq ∗
       ((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* usage ∗ F)
      (fun sf Q => ∃ bounces' unmap' seq',
        bounces'.length = 32 ∧ (∀ b ∈ bounces', b.toNat ≤ 150) ∧ unmap'.length = 32 ∧
        sf.sp = s0.sp ∧ sf.spAligned = s0.spAligned ∧ RawSlotPureStatePres s0 sf ∧
        (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x5 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 →
          sf.readReg64 r = s0.readReg64 r) ∧
        (31 < sc → sf.readReg64 .x2 = s0.readReg64 .x2) ∧
        (38 < sc → sf.readReg64 .x5 = 0#64 ∧ sf.readReg64 .x7 = 1#64) ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        Q = (((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* usage ∗
          ((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ unmap' ∗
          ((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq' ∗
          (((rawAllocatorAddrs rawMpl).ctx + 880#64) ↦ₛ bounces' ∗ F))) := by
  refine raw_slot_seq_loaded hcl
    (raw_slot_root_bounces s0 sc unmap bounces seq _ hsc hUnmap hBounces hBnc
      hpc hrun hx22 hx21 hcl) ?_
  rintro s1 Q1 hpc1 hrun1 ⟨bounces', hBncLen, hBncBound, _, hsp1, hal1, hpsp1,
    hx1, hr1, h39, rfl⟩ hcl1
  have hswap :
      (((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ unmap ∗
       ((rawAllocatorAddrs rawMpl).ctx + 880#64) ↦ₛ bounces' ∗
       ((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq ∗
       ((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* usage ∗ F) =
      (((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* usage ∗
       ((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ unmap ∗
       ((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq ∗
       (((rawAllocatorAddrs rawMpl).ctx + 880#64) ↦ₛ bounces' ∗ F)) := by ac_rfl
  rw [hswap]
  have h22 := (hr1 .x22 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hx22
  have h21 := (hr1 .x21 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hx21
  refine raw_slot_seq_loaded hcl1
    (raw_slot_root_seq_usage s1 sc usage unmap seq _ hsc hUse hUnmap hpc1 hrun1 hx1 h22 h21 hcl1) ?_
  rintro s2 Q2 hpc2 hrun2 ⟨unmap', seq', hUnmapLen, _, hsp2, hal2, hpsp2, hr2, h32, rfl⟩ hcl2
  refine SepWP.done hpc2 hrun2 ⟨bounces', unmap', seq', hBncLen, hBncBound, hUnmapLen,
    hsp2.trans hsp1, hal2.trans hal1, hpsp1.trans hpsp2,
    (fun r r1 r2 r3 r5 r7 r8 r9 =>
      (hr2 r r1 r2 r3).trans (hr1 r r1 r3 r5 r7 r8 r9)),
    (fun h => (h32 h).trans (hr1 .x2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))),
    (fun h => ⟨(hr2 .x5 (by decide) (by decide) (by decide)).trans (h39 h).1,
      (hr2 .x7 (by decide) (by decide) (by decide)).trans (h39 h).2⟩), hcl2, rfl⟩

end CaseStudies.AlloyRlp.Proofs.Raw
