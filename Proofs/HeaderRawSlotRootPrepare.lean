module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootPublishCore
public import VerifiedLibraries.Mallocng.Proofs.Cost.UsageBound

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual root entry through bounce/sequence preparation and size selection,
reaching the mmap argument preparation block. The complete caller frame is retained and the real request is
bounded by the allocator's usage-sensitive root-group bound. -/
theorem raw_slot_root_prepare [RlpRawPlaced] (s0 : State) (sc req cnt' : Nat)
    (use : BitVec 64) (usage : List (BitVec 64)) (unmap bounces : List (BitVec 8))
    (seq : BitVec 8) (F : SepProp)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc) (hlo : 1 ≤ cnt') (hhi : cnt' ≤ 32)
    (hgt2048 : 2048 < cnt' * slotStride sc + 16) (hprod : cnt' * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt' * slotStride sc + 20 ≤ 65536)
    (hcnt' : cnt' = Cost.cntSel sc use.toNat)
    (hUse : usage.length = 48) (hUnmap : unmap.length = 32) (hBounces : bounces.length = 32)
    (hBnc : ∀ b ∈ bounces, b.toNat ≤ 150)
    (hpc : s0.pc = rawPl26.base + allocSlotOff_root) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 (cnt' * slotStride sc))
    (hx2 : s0.readReg64 .x2 = use) (hx4 : s0.readReg64 .x4 = 4096#64)
    (hx6 : s0.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt'))
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 cnt')
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : s0.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : s0.readReg64 .x25 = BitVec.ofNat 64 req)
    (hx27 : s0.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc))
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_mmap_go) s0
      (((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ unmap ∗
       ((rawAllocatorAddrs rawMpl).ctx + 880#64) ↦ₛ bounces ∗
       ((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq ∗
       ((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* usage ∗ F)
      (fun sc0 Pc0 => ∃ cnt_f len bounces' unmapSeq' seq', RootMmapParamsOk sc cnt_f len ∧
        (cnt_f = 1 → req + 20 ≤ len) ∧ len ≤ Cost.rootBytesAt sc use.toNat ∧
        bounces'.length = 32 ∧ (∀ b ∈ bounces', b.toNat ≤ 150) ∧ unmapSeq'.length = 32 ∧
        sc0.sp = s0.sp ∧ sc0.spAligned = s0.spAligned ∧ RawSlotPureStatePres s0 sc0 ∧
        sc0.readReg64 .x19 = s0.readReg64 .x19 ∧ sc0.readReg64 .x20 = BitVec.ofNat 64 cnt_f ∧
        sc0.readReg64 .x21 = BitVec.ofNat 64 sc ∧ sc0.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx ∧
        sc0.readReg64 .x23 = s0.readReg64 .x23 ∧ sc0.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧
        sc0.readReg64 .x26 = BitVec.ofNat 64 len ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sc0.mem ∧
        Pc0 = (((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* usage ∗
          ((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ unmapSeq' ∗
          ((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq' ∗
          (((rawAllocatorAddrs rawMpl).ctx + 880#64) ↦ₛ bounces' ∗ F)))
      (fun _ => ⌜False⌝) := by
  have hx19 : s0.readReg64 .x19 = s0.readReg64 .x19 := rfl
  have hx23 : s0.readReg64 .x23 = s0.readReg64 .x23 := rfl
  refine SepWP.seq (raw_slot_root_context s0 sc usage unmap bounces seq F hsc hUse hUnmap hBounces hBnc
    hpc hrun hx22 hx21 hcl) ?_
  rintro s1 P1 hpc1 hrun1 ⟨bounces', unmapSeq', seq', hBncL', hBnc', hUnmL', hsp1, hal1,
    hpsp1, hr1, h32, h39, hcl1, rfl⟩
  refine raw_slot_seq_loaded hcl1 (raw_slot_root_size_select s1 sc req cnt' _ hsc hReq hlo hhi hgt2048 hprod h25 hpc1 hrun1
        (by rw [hr1 .x0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx0])
        (by rw [hr1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx4])
        (by rw [hr1 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx6])
        (fun h => (h39 h).2)
        (by rw [hr1 .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx20])
        (by rw [hr1 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx21])
        (by rw [hr1 .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx24])
        (by rw [hr1 .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx25])
        (by rw [hr1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx27])) ?_
  rintro s3 P3 hpc3 hrun3 ⟨cnt_f, len, hOk, hRq, ⟨c, hrel, hLen⟩, _, hsp3, hal3, hpsp3, hx20_3, hx26_3, hr3, hP3⟩ hcl3; rw [hP3]
  have hRB : len ≤ Cost.rootBytesAt sc use.toNat := Cost.rootLen_le_rootBytesAt' hsc hcnt' hgt2048 hrel
    (fun h => ⟨by rw [h32 (by omega), hx2],
      (h39 h).1⟩) hLen
  have hrKeep : ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x5 →
      r ≠ .x7 → r ≠ .x8 → r ≠ .x9 → r ≠ .x20 → r ≠ .x25 → r ≠ .x26 → r ≠ .x27 →
      s3.readReg64 r = s0.readReg64 r := by
    intro r r0 r1 r2 r3 r5 r7 r8 r9 r20 r25 r26 r27
    exact (hr3 r r0 r1 r3 r20 r25 r26 r27).trans (hr1 r r1 r2 r3 r5 r7 r8 r9)
  exact SepWP.done hpc3 hrun3 ⟨cnt_f, len, bounces', unmapSeq', seq', hOk, hRq, hRB,
    hBncL', hBnc', hUnmL', hsp3.trans hsp1, hal3.trans hal1, hpsp1.trans hpsp3,
    (hrKeep .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)), hx20_3,
    (hrKeep .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21,
    (hrKeep .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx22,
    (hrKeep .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    (hrKeep .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx24,
    hx26_3, hcl3, rfl⟩

end CaseStudies.AlloyRlp.Proofs.Raw
