module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocLargeGroup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Real group initialization and concrete absorption at the common malloc
join. Freshness from every current dynamic root is derived from the actual
returned ownership. The prefix's real mapping/no-orphan facts are retained
through all stores; no allocator or independent disjointness premise. -/
theorem tierCAllocatorVm_malloc_large_init_core [RlpTierCHeapPlaced]
    (sOrig s0 : State) (mapped : Memory) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (m mb : BitVec 64) (req : Nat)
    (hw : MallocngWFInflight 1 (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hres : st.reservedMetas = [m])
    (hgt : 131051 < req) (hreq : req ≤ MallocngMaxAllocSize)
    (hne : mb ≠ 0#64) (hal : 4096 ∣ mb.toNat)
    (hfit : mb.toNat + pageAlignUp (req + 20) ≤ 2^48)
    (hmap : MmapNewInRegion mb (pageAlignUp (req + 20)) sOrig.mem mapped)
    (hno : MallocngNoOrphanMappings ivs (dynamicRootRegions st) mapped s0.mem)
    (hpc : s0.pc = tierCLargeInitPl27.base + 580#64) (hrun : s0.status = .Running)
    (h0 : s0.readReg64 .x0 = m) (h19 : s0.readReg64 .x19 = mb)
    (h20 : s0.readReg64 .x20 = BitVec.ofNat 64 req)
    (h24 : s0.readReg64 .x24 = pageOf (nestedMpl.ρ "__malloc_lock"))
    (h25 : s0.readReg64 .x25 = pageOf (nestedMpl.ρ "__malloc_context")) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let len := pageAlignUp (req + 20)
    let after := mkLargeGroupSt st m mb len
    SepWP (tierCLargeInitPC27.rebase tierCLargeInitPl27.base (fun _ => none))
      (tierCLargeInitPl27.base + 416#64) s0
      (MallocngCoreStInflightA 1 γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        (m ↦ₛ List.replicate 40 0#8) ∗ (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len)
      (fun sf Q => sf.sp = s0.sp ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ MallocngProcPreserved s0 sf ∧
        MallocImplUntouchedCS s0 sf ∧ sf.readReg64 .x0 = nestedMpl.ρ "__malloc_lock" ∧
        sf.readReg64 .x19 = BitVec.zeroExtend 64 (st.ctx.mmapCounter + 1#32) ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 req ∧ sf.readReg64 .x21 = 0#64 ∧
        sf.readReg64 .x22 = m ∧ sf.readReg64 .x23 = 0#64 ∧
        after.reservedMetas = [] ∧ totalLiveCount after = totalLiveCount st ∧
        ((mkLargeGroup m mb len).isMmapped = true →
          ∀ a, InRegion ((mkLargeGroup m mb len).slotStart 0) (mkLargeGroup m mb len).stride a →
            after.byteVal a = 0#8) ∧
        MallocngNoOrphanMappings ivs (dynamicRootRegions after) sOrig.mem sf.mem ∧
        (Q ⊢ MallocngCoreStInflightA 1 γ A brkStart sf.brk b.liveCost b.peakCost after)) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let len := pageAlignUp (req + 20)
  have hwA : MallocngWFInflight 1 A.base brkStart s0.brk b.liveCost b.peakCost st := hw
  obtain ⟨_, _, _, hlo, hmod, _, _, _, _, _, _, _, hpacked⟩ := large_mmap_len_bounds
    (peakCount := b.peakCount) hgt hreq
  apply SepWP.with_sat
  rintro ⟨R, hm⟩
  have hmD : s0.mem ⊨ (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗
      MallocngCoreStInflightA 1 γ A brkStart s0.brk b.liveCost b.peakCost st ∗
      ((m ↦ₛ List.replicate 40 0#8) ∗ R) := Satisfies.of_entails hm (by sep_entail)
  have hdisj := fresh_mmap_disjoint_A hmD (Nat.mod_eq_zero_of_dvd hal) hmod hlo hfit
  have hmNe : m ≠ 0#64 := by
    have hmem : m ∈ allMetaSlots st :=
      (hw.free_bump_metas_wf.2.2.2.2.2 _).mp
        (List.mem_append_right _ (by rw [hres]; exact List.mem_cons_self))
    exact ((mem_allMetaSlots_props hw).1 m hmem).1
  let rest : SepProp := MallocngLiveAuth γ st.liveMap ∗
    (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
    ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st)
  have hcore : MallocngCoreStInflightA 1 γ A brkStart s0.brk b.liveCost b.peakCost st =
      (nestedMpl.ρ "__malloc_context" ↦ₛ st.ctx.toBytes) ∗ rest := by
    simp only [MallocngCoreStInflightA, pure_sepConj_of_true hwA]
    dsimp only [rest]
    simp only [A, tierCAllocator_addrs, heapMallocngAddrs, mallocngAddrsOfPlacement]
    ac_rfl
  rw [hcore]
  have hinit := tierCAllocatorVm_malloc_large_init (s0 := s0) (F := memMapped mb len ∗ rest)
    (oom := fun _ => ⌜False⌝)
    hw.ctx_lens.1 hw.ctx_lens.2.1 hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1
    (by simp only [hw.ctx_lens.2.2.2.2.1, List.length_replicate]) hlo hmNe (hpacked m mb)
    hpc hrun rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ h0 h19 h20 h24 h25
  refine SepWP.weaken_pre (by sep_entail) (SepWP.mono hinit ?_ (by wp_close_oom_default))
  intro sf Q hpcf hrunf ⟨⟨hspf, hbrkf, hperm, hphys, hproc, hcs, h0f, h19f, h20f, h21f, h22f, h23f⟩, he⟩
  have hwf : MallocngWFInflight 1 A.base brkStart sf.brk b.liveCost b.peakCost st := hbrkf ▸ hwA
  obtain ⟨hresf, hcount, _, _, _, _, _, _, hzero, hnoFinal, _, hbundle⟩ :=
    tierCAllocatorLarge_group_bundle A (γ := γ) (ivs0 := ivs) (m0 := sOrig.mem)
      (m1 := mapped) (m2 := mapped) (m3 := s0.mem) (mf := sf.mem)
      hwf hres hne hal hlo hmod hfit hmap rfl hno hperm hdisj
  refine ⟨hspf, hbrkf, hperm, hphys, hproc, hcs, h0f, h19f, h20f, h21f, h22f, h23f,
    hresf, hcount, hzero, hnoFinal, Entails.trans he ?_⟩
  refine Entails.trans ?_ hbundle
  dsimp only [rest, len]
  simp only [A, tierCAllocator_addrs, heapMallocngAddrs, mallocngAddrsOfPlacement]
  sep_entail

end CaseStudies.AlloyRlp.Proofs
