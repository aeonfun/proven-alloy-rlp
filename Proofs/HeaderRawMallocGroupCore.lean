module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocGroupStores

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The pending mapping and every old dynamic root belong to the newly
constructed large-group root list, with its exact page-aligned length. -/
theorem raw_malloc_large_group_roots (st : MallocngSt) (m mb : BitVec 64) (len : Nat)
    (hpos : 4096 ≤ len) (halign : len % 4096 = 0) :
    ∀ r ∈ dynamicRootRegions st ++ [(mb, len)],
      r ∈ dynamicRootRegions (mkLargeGroupSt st m mb len) := by
  intro r hr
  have hmap : 0 < len / 4096 := by omega
  have hmul : len / 4096 * 4096 = len := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero halign)
  simp only [dynamicRootRegions, mkLargeGroupSt, mkLargeGroup, List.filter_cons,
    decide_eq_true hmap, ite_true, List.map_cons, hmul]
  rcases List.mem_append.mp hr with hold | hnew
  · unfold dynamicRootRegions at hold
    rcases List.mem_append.mp hold with hstatic | hgroup
    · exact List.mem_append_left _ hstatic
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hgroup)
  · have he : r = (mb, len) := by simpa using hnew
    subst r
    exact List.mem_append_right _ List.mem_cons_self

/-- Actual group construction and exact core reseal. All arithmetic comes
from the incoming large request and all root disjointness comes from the
owned pending mapping and original core. The reserved slot premise is a
local metadata result; it is not a decoder boundary assumption. -/
theorem raw_malloc_large_group_core [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (liveCost peakCost : Nat) (γ : GhostName) (m mb : BitVec 64) (req : Nat)
    (hres : st.reservedMetas = [m])
    (hmb : mb ≠ 0#64) (hmbAlign : 4096 ∣ mb.toNat)
    (hfit : mb.toNat + pageAlignUp (req + 20) ≤ 2^48)
    (hlarge : 131051 < req) (hmax : req ≤ MallocngMaxAllocSize)
    (hm : m ≠ 0#64)
    (hpc : s0.pc = rawPl27.base + 580#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = m) (hx19 : s0.readReg64 .x19 = mb)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 req)
    (hx24 : s0.readReg64 .x24 = pageOf (rawPl27.ρ "__malloc_lock"))
    (hx25 : s0.readReg64 .x25 = pageOf (rawPl27.ρ "__malloc_context"))
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let len := pageAlignUp (req + 20)
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 416#64) s0
      (MallocngCoreStInflightA 1 γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗
        (m ↦ₛ List.replicate 40 0#8) ∗ (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len)
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        MallocngProcPreserved s0 sf ∧ RawMallocGroupPreserved s0 sf ∧
        sf.readReg64 .x0 = rawPl27.ρ "__malloc_lock" ∧
        sf.readReg64 .x19 = BitVec.zeroExtend 64 (st.ctx.mmapCounter + 1#32) ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 req ∧ sf.readReg64 .x21 = 0#64 ∧
        sf.readReg64 .x22 = m ∧ sf.readReg64 .x23 = 0#64 ∧
        physPlusRw sf = physPlusRw s0 ∧
        MallocngNoOrphanMappings (dynamicRootRegions st ++ [(mb, len)])
          (dynamicRootRegions (mkLargeGroupSt st m mb len)) s0.mem sf.mem ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (MallocngCoreStInflightA 1 γ (rawAllocatorAddrs rawMpl)
          s0.brkStart s0.brk liveCost peakCost (mkLargeGroupSt st m mb len))) := by
  intro len
  obtain ⟨_, _, _, hlo, hmod, _, _, _, _, _, _, _, hpk⟩ :=
    large_mmap_len_bounds (peakCount := 0) hlarge hmax
  apply SepWP.of_reaches_pc
  intro R hmem
  have hmapping : s0.mem ⊨ (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗
      MallocngCoreStInflightA 1 γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗ ((m ↦ₛ List.replicate 40 0#8) ∗ R) := by
    exact Satisfies.mono (by sep_entail) hmem
  have hdisj := fresh_mmap_disjoint_A hmapping (Nat.mod_eq_zero_of_dvd hmbAlign) hmod hlo hfit
  apply SepWP.to_reaches_pc (P := MallocngCoreStInflightA 1 γ (rawAllocatorAddrs rawMpl)
    s0.brkStart s0.brk liveCost peakCost st ∗
      (m ↦ₛ List.replicate 40 0#8) ∗ (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len) (R := R) _ hmem
  have hpre : (MallocngCoreStInflightA 1 γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
      (m ↦ₛ List.replicate 40 0#8) ∗ (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len) ⊢
    ⌜MallocngWFInflight 1 (rawAllocatorAddrs rawMpl).base
      s0.brkStart s0.brk liveCost peakCost st⌝ ∗
    (MallocngCoreStInflightA 1 γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
      (m ↦ₛ List.replicate 40 0#8) ∗ (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len) := by
    unfold MallocngCoreStInflightA
    simp only [sepConj_assoc]
    exact Entails.pure_left fun h => Entails.pure_right h (Entails.pure_right h (Entails.refl _))
  apply SepWP.weaken_pre hpre
  apply SepWP.pure_elim
  intro hwf
  rw [raw_malloc_core_context _ _ _ _ _ _ _ _ hwf]
  let F := memMapped mb len ∗ rawMallocSeqCoreRest γ (rawAllocatorAddrs rawMpl) st
  have hc := raw_malloc_large_group_stores (s0 := s0) (s := s0) (F := F) (oom := fun _ => ⌜False⌝)
    hwf.ctx_lens.1 hwf.ctx_lens.2.1 hwf.ctx_lens.2.2.1 hwf.ctx_lens.2.2.2.1
    (by simp [hwf.ctx_lens.2.2.2.2.1]) hlo hm (hpk m mb) hpc hrun rfl
    (by simp [MallocngProcPreserved]) (by simp [RawMallocGroupPreserved, MallocImplUntouchedCS])
    hx0 hx19 hx20 hx24 hx25
  refine SepWP.weaken_pre ?_ (SepWP.mono_frozen
    (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hcl hc ?_)
  · simp only [raw_malloc_context_addr, F]
    sep_entail
  intro sf Q _ _ hclF ⟨⟨hsp, hbrk, hp, hproc, hcs, h0, h19, h20, h21, h22, h23⟩, hQ⟩
  have hrw := rwBytes_congr (fun a => congrFun hp a)
  refine ⟨⟨hsp, hbrk, hp, hproc, hcs, h0, h19, h20, h21, h22, h23,
    by simp only [physPlusRw, hrw, hcs.2.2], ?_, hclF⟩, Entails.trans hQ ?_⟩
  · intro a hmap hs
    rcases hs with hnew | hold
    · have holdmap : (s0.mem.perm a).mapped = true := by rwa [hp] at hmap
      rw [holdmap] at hnew
      contradiction
    · rcases hold with ⟨r, hr, hin⟩
      exact ⟨r, raw_malloc_large_group_roots st m mb len hlo hmod r hr, hin⟩
  · have ha := createLargeMmapGroup_absorb (γ := γ) hwf hres hmb
      (Nat.mod_eq_zero_of_dvd hmbAlign) hlo hmod hfit hdisj
    refine Entails.trans ?_ ha
    simp only [raw_malloc_context_addr, F, rawMallocSeqCoreRest, rawMetaCoreRest, mkLargeGroupSt]
    sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
