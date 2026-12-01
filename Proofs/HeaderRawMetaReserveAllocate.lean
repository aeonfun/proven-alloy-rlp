module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaReserveFinish
public import CaseStudies.AlloyRlp.Proofs.HeaderRawUpgradeComposition

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

def rawMetaReserveStorage [RlpRawPlaced] (ctx mb pages shift tp : BitVec 64) (errnoVal : BitVec 32)
    (len : Nat) (s0 : State) : SepProp :=
  stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
    ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
    (mb ↦ₙ List.replicate 4096 0#8) ∗
    ((mb + 4096#64) ↦ₛ List.replicate 4096 0#8) ∗
    ((mb + 8192#64) ↦ₙ List.replicate (len - 8192) 0#8) ∗ memMapped mb len ∗
    (((ctx + 40#64) ↦₆₄ (pages - 1#64)) ∗ ((ctx + 48#64) ↦₆₄ (shift + 1#64)) ∗
      ((ctx + 72#64) ↦₆₄ (mb + 4096#64)))

private theorem stack64_split48 (s : State) : stackFrame s 64 =
    (memRegion (s.sp - 64#64) 16 ∗ stackFrame s 48) := by
  exact memRegion_split_sub s.sp 64 16 48

private theorem protNone_split_meta (mb : BitVec 64) (len : Nat) (hlen : 8192 ≤ len) :
    (mb ↦ₙ List.replicate len 0#8) =
      ((mb ↦ₙ List.replicate 4096 0#8) ∗
        ((mb + 4096#64) ↦ₙ List.replicate 4096 0#8) ∗
        ((mb + 8192#64) ↦ₙ List.replicate (len - 8192) 0#8)) := by
  have hl : len = 4096 + (4096 + (len - 8192)) := by omega
  conv => lhs; rw [hl, List.replicate_add, pointsToBytesProtNone_append,
    List.replicate_add, pointsToBytesProtNone_append]
  simp only [List.length_replicate]
  congr 3
  bv_arith

/-- Complete real metadata reservation and first-page activation. The
request establishes its arguments; mmap creates the exact reservation;
the normal tail stores the context, activates its owned page and reaches
+672. Normal and terminal OOM retain physical and permission accounting.
All remaining reservation bytes and mapping ownership are returned. -/
theorem raw_meta_reserve_allocate [RlpRawPlaced] (s0 : State)
    (ctx shift priorCount priorArea tp : BitVec 64) (errnoVal : BitVec 32) (len : Nat)
    (hge : 8192 ≤ len) (hmax : len ≤ 2^63 - 2) (hdiv : 4096 ∣ len)
    (hlen : (4096#64 * (2#64 <<< (shift.toNat % 64))).toNat = len)
    (hpc : s0.pc = rawPl25.base + 332#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x23 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (htwo : s0.readReg64 .x22 = 2#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let pages := 2#64 <<< (shift.toNat % 64)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      (((ctx + 48#64) ↦₆₄ shift) ∗
        (((ctx + 40#64) ↦₆₄ priorCount) ∗ ((ctx + 72#64) ↦₆₄ priorArea) ∗
          stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))
      (fun sf Q => ∃ mb : BitVec 64, sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        MallocngProcPreserved s0 sf ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = mb + 4096#64 ∧ sf.readReg64 .x24 = 4096#64 ∧
        physPlusRw s0 ≤ physPlusRw sf ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        (Q ⊢ rawMetaReserveStorage ctx mb pages shift tp errnoVal len s0))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  have hreq := raw_meta_mmap_reserve_request s0 ctx shift hpc hrun hctx hpage htwo
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ hp => hp)) ?_
  intro sm Q hpcm hrunm
    ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx22, hlr, hspm, hmem, hphys, hbrk, hproc,
      hx20, hx23, hx24⟩, hQ⟩
  apply SepWP.weaken_pre (Entails.trans (sepConj_mono_left hQ) (by
    exact (show ((ctx + 48#64) ↦₆₄ shift) ∗
      (((ctx + 40#64) ↦₆₄ priorCount) ∗ ((ctx + 72#64) ↦₆₄ priorArea) ∗
        stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
        ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ⊢
      (stackFrame sm 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal)) ∗
        (((ctx + 48#64) ↦₆₄ shift) ∗ ((ctx + 40#64) ↦₆₄ priorCount) ∗
          ((ctx + 72#64) ↦₆₄ priorArea) ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) from by
            simp only [stackFrame, hspm]; sep_frame)))
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hc : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have hpot : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hmem, hphys]
  have hcall := raw_meta_mmap_reserve_call sm tp errnoVal len (by omega) hmax
    hpcm hrunm hspA htpM hx0 (by rw [hx1, hlen])
    (by simp only [State.readReg32, hx2]; rfl)
    (by simp only [State.readReg32, hx3]; rfl) hx4 hx5 hc
  rw [hlr] at hcall
  have hcall' := SepWP.mono hcall (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
      (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) (by
        intro sf R _ hm
        simp only [sepConj_assoc, satisfies_pure_sepConj, rawAllocatorMmapReserveSpec] at hm
        rw [satisfies_pure_sepConj]
        rcases hm with ⟨hpotF, ⟨_, _, _, hpermF, hphysF, _, hgap⟩, hR⟩
        exact ⟨⟨hpotF.trans hpot,
          heapRwUpgrade_of_perm _ _ [] (fun a => congrFun (by rw [hmem] at hpermF; exact hpermF) a),
          Or.inr (by rwa [pageAlignUp_of_dvd hdiv] at hgap), hphysF.trans hphys⟩, hR⟩)
  have hcallCL := SepWP.mono_frozen
    (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hc hcall'
    (fun sf T _ _ hclF hp => And.intro hclF hp)
  refine heapVecU8_seq_frame hcallCL ?_
  intro sc T hpcc hrunc ⟨hclC, hspC, hcs, hpotC, hT⟩
  apply SepWP.weaken_pre (sepConj_mono_left hT)
  simp only [rawAllocatorMmapReserveSpec, sepExists_sepConj_left]
  apply SepWP.exists_elim
  intro mb
  rw [pageAlignUp_of_dvd hdiv, sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hprocC, hbrkC, hmb, _, hne, halign, hfit, _, hperm, hphysC, hfresh⟩
  have hspC0 : sc.sp = s0.sp := hspC.trans hspm
  have hspAC : sc.spAligned = true := by simpa only [State.spAligned, hspC0] using hsp
  have hmbNat : (mb + 4096#64).toNat = mb.toNat + 4096 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfinish := raw_meta_reserve_finish sc ctx mb (2#64 <<< (shift.toNat % 64))
    shift priorCount priorArea (List.replicate 4096 0#8) (by simp)
    hpcc hrunc hspAC hmb hne halign (by omega)
    (hcs.2.2.2.1.trans hx22) (hcs.2.2.2.2.1.trans hx23)
    (hcs.2.2.2.2.2.1.trans hx24) hclC
  have hsplit := protNone_split_meta mb len hge
  apply SepWP.weaken_pre (show
      (stackFrame sm 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
        (mb ↦ₙ List.replicate len 0#8) ∗ memMapped mb len) ∗
        (((ctx + 48#64) ↦₆₄ shift) ∗ ((ctx + 40#64) ↦₆₄ priorCount) ∗
          ((ctx + 72#64) ↦₆₄ priorArea) ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ⊢
      ((((ctx + 40#64) ↦₆₄ priorCount) ∗ ((ctx + 48#64) ↦₆₄ shift) ∗
        ((ctx + 72#64) ↦₆₄ priorArea)) ∗
        (stackFrame sc 48 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          ((mb + 4096#64) ↦ₙ List.replicate 4096 0#8))) ∗
      (memRegion (s0.sp - 64#64) 16 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
        (mb ↦ₙ List.replicate 4096 0#8) ∗
        ((mb + 8192#64) ↦ₙ List.replicate (len - 8192) 0#8) ∗ memMapped mb len) from by
          rw [stack64_split48 sm, hsplit]
          simp only [stackFrame, hspm, hspC0]
          sep_frame)
  have hfinish' := SepWP.mono hfinish (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
      (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) (by
        intro sf R _ hm
        rw [satisfies_pure_sepConj] at hm ⊢
        rcases hm with ⟨⟨hpotF, hpermF, hphysF, hshort, _⟩, hR⟩
        have hup : HeapRwUpgrade s0.mem sf.mem [] := by
          apply raw_rw_upgrade_of_subset
          intro a hr
          rw [hpermF] at hr
          have hb := raw_rw_subset_reserve sm.mem mb len a (by rwa [← hperm])
          rwa [hmem] at hb
        exact ⟨⟨hpotF.trans (hpotC.trans hpot), hup, Or.inl hshort, by rw [hphysF, hphysC, hphys]⟩, hR⟩)
  refine heapVecU8_seq_frame hfinish' ?_
  intro sf U hpcf hrunf ⟨⟨hpotF, hspF, hprocF, hx20F, hx21F, hx24F, hupF, hclF, hbrkF⟩, hU⟩
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    rcases hprocC with ⟨hfC, htC, hpC, hbC, hoC, hsC, haC⟩
    simpa only [MallocngProcPreserved, hfC, htC, hpC, hbC, hoC, hsC, haC,
      hf, ht, hp, hb, ho, hs, ha] using hprocF
  have hup : HeapRwUpgrade s0.mem sf.mem [] := by
    have hu := raw_meta_activation_after_reserve sm.mem sc.mem sf.mem mb len hge hfresh hperm hupF
    simpa only [HeapRwUpgrade, hmem] using hu
  apply SepWP.done hpcf hrunf
  refine ⟨mb, hspF.trans hspC0, ?_, hproc0, hx20F.trans (hcs.2.1.trans hx20), hx21F, hx24F,
    by rwa [hpotC, hpot] at hpotF, hup, hclF, ?_⟩
  · exact hbrkF.trans (hbrkC.trans hbrk)
  · apply Entails.trans (sepConj_mono_left hU)
    unfold rawMetaReserveStorage
    rw [stack64_split48 s0]
    simp only [stackFrame, hspC0]
    sep_frame

/-- Every numerical reserve obligation in the complete request-to-activation
proof follows from the existing concrete inflight allocator invariant. -/
theorem raw_meta_reserve_state_allocate [RlpRawPlaced] (s0 : State)
    (ctx priorCount priorArea tp : BitVec 64) (errnoVal : BitVec 32)
    {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost peakCount : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hfree : st.freeMetas = [])
    (hbump : st.bumpMetas = []) (havail : st.availMetaPages = [])
    (hcount : totalLiveCount st ≤ peakCount)
    (hpc : s0.pc = rawPl25.base + 332#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x23 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (htwo : s0.readReg64 .x22 = 2#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    let pages := 2#64 <<< (st.ctx.metaAllocShift.toNat % 64)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      (((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗
        (((ctx + 40#64) ↦₆₄ priorCount) ∗ ((ctx + 72#64) ↦₆₄ priorArea) ∗
          stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))
      (fun sf Q => ∃ mb : BitVec 64, sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        MallocngProcPreserved s0 sf ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = mb + 4096#64 ∧ sf.readReg64 .x24 = 4096#64 ∧
        physPlusRw s0 ≤ physPlusRw sf ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        (Q ⊢ rawMetaReserveStorage ctx mb pages st.ctx.metaAllocShift tp errnoVal len s0))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  obtain ⟨hlen, hge, hle, hdiv, _⟩ := raw_meta_reserve_envelope hwf
    hinflight hfree hbump havail hcount
  exact raw_meta_reserve_allocate s0 ctx st.ctx.metaAllocShift priorCount priorArea tp errnoVal
    (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) hge (by omega) hdiv hlen
    hpc hrun hsp htp hctx hpage htwo hcl

end CaseStudies.AlloyRlp.Proofs.Raw
