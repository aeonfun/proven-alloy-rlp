module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocPotential
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocDefault
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocLargeEnv

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Normal result in the same concrete interface vocabulary used by the
reviewed heap contract. The extra mapping resources stays explicit. -/
def rawMallocPotentialEnvStorage [RlpRawPlaced] (s0 sf : State) (bud : MallocngBudget)
    (γ : GhostName) (tp brkStart req : BitVec 64) (ivs : List (BitVec 64 × Nat))
    : SepProp :=
  ∃∗ Extra : SepProp,
  ⌜MallocngBlockWf (sf.readReg64 .x0) req.toNat ∧
    MallocngCallAccounting 16 (MallocngTightStepBound req.toNat bud.peakCount) s0 sf⌝ ∗
  VerifiedLibraries.Mallocng.Proofs.mallocngIface.Block γ (sf.readReg64 .x0) req.toNat ∗
  memRegion (sf.readReg64 .x0) req.toNat ∗
  MallocngPostEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (rawAllocatorAddrs rawMpl)
    tp brkStart (mallocngAllocBudget true req.toNat bud) ivs s0 sf ∗ stackFrame s0 704 ∗
  Extra

/-- Repackage the completed concrete all-size result, deriving both its block
ownership and exact reviewed post-environment rather than assuming them. -/
theorem raw_malloc_potential_storage_env [RlpRawPlaced] (s0 sf : State) (st : MallocngSt)
    (bud : MallocngBudget) (γ : GhostName) (tp brkStart req : BitVec 64)
    (ivs : List (BitVec 64 × Nat)) (hbrks : s0.brkStart = brkStart)
    (hivs : ivs = dynamicRootRegions st) :
    rawMallocRetainedPost γ tp s0.brkStart bud (dynamicRootRegions st) req.toNat s0 sf ⊢
      rawMallocPotentialEnvStorage s0 sf bud γ tp brkStart req ivs := by
  unfold rawMallocRetainedPost rawMallocSuccessPost rawMallocSuccessBody
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  apply Entails.sepExists_elim; intro Extra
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
  unfold rawMallocPotentialEnvStorage
  apply Entails.sepExists_right Extra
  rw [hx0]
  apply Entails.pure_right ⟨hwf, haccount⟩
  rw [hbrks]
  dsimp only [bf] at henv
  refine Entails.trans ?_ (sepConj_mono htoken (sepConj_mono hbytes
    (sepConj_mono henv (sepConj_mono (Entails.refl _) (Entails.refl Extra)))))
  sep_entail

/-- Actual default_malloc on every supported request, from the exact real-interface
entry heap. Its original state/count is obtained from the owned heap; no
extra invariant premise or successful syscall is supplied by the caller. -/
theorem raw_malloc_default_potential_env [RlpRawPlaced] (s0 : State) (bud : MallocngBudget)
    (γ : GhostName) (tp brkStart req : BitVec 64) (ivs : List (BitVec 64 × Nat))
    (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = rawPl22.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC22.rebase rawPl22.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (rawAllocatorAddrs rawMpl)
        tp brkStart bud ivs s0 ∗ stackFrame s0 704)
      (sepPostState (RawMallocPotentialReturned bud.peakCount s0)
        (fun sf => rawMallocPotentialEnvStorage s0 sf bud γ tp brkStart req ivs))
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound req.toNat bud.peakCount⌝) := by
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
  have hdef : SepWP (rawPC22.rebase rawPl22.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl) s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704 ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl))
      (sepPostState (RawMallocPotentialReturned bud.peakCount s0)
        (rawMallocRetainedPost γ tp s0.brkStart bud (dynamicRootRegions st) req.toNat s0))
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound req.toNat bud.peakCount⌝) := by
    wp_step
    exact raw_malloc_potential_call st bud γ tp req hc hmax
      (rawPC22.rebase rawPl22.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
      (s0.setPC rawPl27.base) rfl hrun hsp htp hx0 hcl
  refine SepWP.weaken_pre ?_ (SepWP.mono hdef ?_)
  · rw [hbrks]
    apply Entails.of_eq
    ac_rfl
  rintro sf Q _ _ ⟨hp, hQ⟩
  exact ⟨hp, Entails.trans hQ
    (raw_malloc_potential_storage_env s0 sf st bud γ tp brkStart req ivs hbrks hivs)⟩

end CaseStudies.AlloyRlp.Proofs.Raw
