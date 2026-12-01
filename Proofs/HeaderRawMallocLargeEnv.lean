module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocDefault

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Reseal the real interface heap from its exact next core/count/runtime.
This is a proved spatial conversion, with no interface-facts assumption. -/
theorem raw_malloc_pack_post_env (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (tp brkStart : BitVec 64) (bf : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (st' : MallocngSt) (s0 sf : State)
    (hno : MallocngNoOrphanMappings ivs0 (dynamicRootRegions st') s0.mem sf.mem)
    (hcount : MallocngCountIvsWF bf (dynamicRootRegions st') st')
    (htp : sf.tpidrEl0 = tp) (hbrks : sf.brkStart = brkStart) :
    (MallocngRoTablesA A ∗ MallocngCoreStA γ A brkStart sf.brk bf.liveCost bf.peakCost st' ∗
      MallocngRuntime A tp) ⊢ MallocngPostEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface
        γ A tp brkStart bf ivs0 s0 sf := by
  have hh : (MallocngRoTablesA A ∗ MallocngCoreStA γ A brkStart sf.brk bf.liveCost bf.peakCost st' ∗
      MallocngRuntime A tp) ⊢ VerifiedLibraries.Mallocng.Proofs.mallocngIface.MallocngHeap
        γ A tp brkStart sf.brk bf (dynamicRootRegions st') := by
    rw [mallocngHeap_split_runtime]
    change _ ⊢ MallocngCoreImpl γ A brkStart sf.brk bf (dynamicRootRegions st') ∗ _
    rw [MallocngCoreImpl_eq, ← sepConj_assoc]
    exact sepConj_mono_left (sepConj_mono_right
      (Entails.sepExists_right st' (Entails.pure_right hcount (Entails.refl _))))
  unfold MallocngPostEnv MallocngEnv
  exact Entails.sepExists_right (dynamicRootRegions st')
    (Entails.pure_right hno (Entails.pure_right ⟨htp, hbrks⟩ hh))

/-- Normal result in the same concrete interface vocabulary used by the
reviewed heap contract. The extra accepted-brk token stays explicit. -/
def rawMallocLargeEnvStorage [RlpRawPlaced] (s0 sf : State) (bud : MallocngBudget)
    (γ : GhostName) (tp brkStart req : BitVec 64) (ivs : List (BitVec 64 × Nat))
    (initDone : BitVec 32) : SepProp :=
  ⌜MallocngBlockWf (sf.readReg64 .x0) req.toNat ∧
    MallocngCallAccounting 16 (MallocngTightStepBound req.toNat bud.peakCount) s0 sf⌝ ∗
  VerifiedLibraries.Mallocng.Proofs.mallocngIface.Block γ (sf.readReg64 .x0) req.toNat ∗
  memRegion (sf.readReg64 .x0) req.toNat ∗
  MallocngPostEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (rawAllocatorAddrs rawMpl)
    tp brkStart (mallocngAllocBudget true req.toNat bud) ivs s0 sf ∗ stackFrame s0 704 ∗
  ∃∗ sc : State, if sf.brk = sc.brk then emp else memMapped sc.brk
    (if initDone = 0#32 then 8192 else 4096)

/-- Repackage the completed concrete large result, deriving both its block
ownership and exact reviewed post-environment rather than assuming them. -/
theorem raw_malloc_large_storage_env [RlpRawPlaced] (s0 sf : State) (st : MallocngSt)
    (bud : MallocngBudget) (γ : GhostName) (tp brkStart req : BitVec 64)
    (ivs : List (BitVec 64 × Nat)) (hbrks : s0.brkStart = brkStart)
    (hivs : ivs = dynamicRootRegions st) :
    rawMallocLargeStorage s0 sf st bud γ tp req ⊢
      rawMallocLargeEnvStorage s0 sf bud γ tp brkStart req ivs (updateSeqSt st).ctx.initDone := by
  unfold rawMallocLargeStorage rawMallocSuccessPost rawMallocSuccessBody
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  apply Entails.sepExists_elim; intro sc
  apply Entails.sepExists_elim; intro p
  apply Entails.sepExists_elim; intro bs
  apply Entails.sepExists_elim; intro st'
  apply Entails.pure_left; intro haccount
  rw [sepConj_left_comm (stackFrame s0 704)]
  apply Entails.pure_left; intro hp
  obtain ⟨hx0, htp, hbrk, hwf, hlen, hno, hcount, _⟩ := hp
  let bf := mallocngAllocBudget true req.toNat bud
  have henv := raw_malloc_pack_post_env γ (rawAllocatorAddrs rawMpl) tp brkStart bf ivs st' s0 sf
    (by simpa only [hivs] using hno) hcount htp (hbrk.trans hbrks)
  have htoken : MallocngBlockTokenK γ p req.toNat 0 ⊢
      VerifiedLibraries.Mallocng.Proofs.mallocngIface.Block γ p req.toNat := by
    change _ ⊢ ∃∗ k : Nat, MallocngBlockTokenK γ p req.toNat k
    exact Entails.sepExists_right 0 (Entails.refl _)
  have hbytes : (p ↦ₛ bs) ⊢ memRegion p req.toNat := by
    simpa only [hlen] using pointsToBytes_entails_memRegion p bs
  unfold rawMallocLargeEnvStorage
  rw [hx0]
  apply Entails.pure_right ⟨hwf, haccount⟩
  rw [hbrks]
  dsimp only [bf] at henv
  have hextra : (if sf.brk = sc.brk then emp else memMapped sc.brk
      (if (updateSeqSt st).ctx.initDone = 0#32 then 8192 else 4096)) ⊢
    ∃∗ t : State, if sf.brk = t.brk then emp else memMapped t.brk
      (if (updateSeqSt st).ctx.initDone = 0#32 then 8192 else 4096) :=
    Entails.sepExists_right sc (Entails.refl _)
  refine Entails.trans ?_ (sepConj_mono htoken (sepConj_mono hbytes
    (sepConj_mono henv (sepConj_mono (Entails.refl _) hextra))))
  sep_entail

/-- Actual default_malloc on a large request, from the exact real-interface
entry heap. Its original state/count is obtained from the owned heap; no
extra invariant premise or successful syscall is supplied by the caller. -/
theorem raw_malloc_default_large_env [RlpRawPlaced] (s0 : State) (bud : MallocngBudget)
    (γ : GhostName) (tp brkStart req : BitVec 64) (ivs : List (BitVec 64 × Nat))
    (hlarge : 131051 < req.toNat) (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = rawPl22.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC22.rebase rawPl22.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (rawAllocatorAddrs rawMpl)
        tp brkStart bud ivs s0 ∗ stackFrame s0 704)
      (fun sf Q => ∃ st : MallocngSt, MallocngCountIvsWF bud ivs st ∧
        RawMallocLargeStable s0 sf st bud req ∧
        (Q ⊢ rawMallocLargeEnvStorage s0 sf bud γ tp brkStart req ivs (updateSeqSt st).ctx.initDone))
      (fun sf => ⌜RawMallocLargeOom s0 sf req bud.peakCount⌝) := by
  unfold MallocngEnv
  rw [mallocngHeap_split_runtime]
  change SepWP _ _ _ ((⌜_⌝ ∗
    (MallocngCoreImpl γ (rawAllocatorAddrs rawMpl) brkStart s0.brk bud ivs ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp)) ∗ _) _ _
  rw [MallocngCoreImpl_eq]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  apply SepWP.exists_elim; intro st
  apply SepWP.pure_elim; rintro ⟨htp, hbrks⟩
  rw [sepConj_left_comm (MallocngRoTablesA (rawAllocatorAddrs rawMpl))]
  apply SepWP.pure_elim; intro hcount
  have hivs := hcount.2.2.1
  have hc : MallocngCountIvsWF bud (dynamicRootRegions st) st := by rwa [hivs] at hcount
  refine SepWP.weaken_pre ?_ (SepWP.mono
    (raw_malloc_default_large s0 st bud γ tp req hc hlarge hmax hpc hrun hsp htp hx0 hcl) ?_)
  · rw [hbrks]
    apply Entails.of_eq
    ac_rfl
  intro sf Q _ _ ⟨hp, hQ⟩
  exact ⟨st, hcount, hp, Entails.trans hQ
    (raw_malloc_large_storage_env s0 sf st bud γ tp brkStart req ivs hbrks hivs)⟩

end CaseStudies.AlloyRlp.Proofs.Raw
