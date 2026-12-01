module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSmallPotential
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocLargeInvoke

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Complete actual malloc for every supported request and original heap.
All size branches, recursion, syscalls and restoring RET are proved. On both
normal and terminal OOM outcomes physical-plus-RW potential cannot decrease.
No allocator contract or callee correctness assumption is used. -/
theorem raw_malloc_potential [RlpRawPlaced]
    (entry : State) (st : MallocngSt) (bud : MallocngBudget) (γ : GhostName) (tp req : BitVec 64)
    (hc : MallocngCountIvsWF bud (dynamicRootRegions st) st) (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (htp : entry.tpidrEl0 = tp) (hx0 : entry.readReg64 .x0 = req)
    (hpc : entry.pc = rawPl27.base) (hrun : entry.status = .Running) (hal : entry.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl entry.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (entry.readReg64 .lr) entry
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
        entry.brkStart entry.brk bud.liveCost bud.peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame entry 704 ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl))
      (sepPostState (RawMallocPotentialReturned bud.peakCount entry)
        (rawMallocRetainedPost γ tp entry.brkStart bud (dynamicRootRegions st) req.toNat entry))
      (fun sf => ⌜physPlusRw entry ≤ physPlusRw sf ∧ entry.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound req.toNat bud.peakCount⌝) := by
  by_cases hSmall : req.toNat ≤ 131051
  · refine SepWP.mono (raw_malloc_small_potential entry st bud γ tp req _ hc hSmall htp hx0 hpc hrun hal hcl)
      (fun _ _ _ _ h => h) ?_
    intro sf R _ ho
    rw [satisfies_pure_sepConj] at ho ⊢
    obtain ⟨sc, call, hd, hh⟩ := ho.1.2
    have hcharge := raw_slot_recursive_oom_charge hh
    have hb := raw_slot_charge_le_malloc sc req.toNat bud.peakCount
    have he := hd.high.2.2
    exact ⟨⟨ho.1.1, by omega⟩, ho.2⟩
  · refine SepWP.mono (raw_malloc_large_return entry st bud γ tp req hc (by omega) hmax hx0 hpc hrun hal htp hcl)
      ?_ ?_
    · rintro sf Q _ _ ⟨⟨hs, hcs, hp, hpot, hcharge, _, _, _, hclF⟩, hQ⟩
      refine ⟨⟨hs, hcs, hp, hclF, hpot, ?_⟩, Entails.trans hQ ?_⟩
      · have hpg := pageAlignUp_lt (req.toNat + 20)
        rw [hx0]
        unfold rawMallocPhysicalBound allocMetaPlacedByteBound at *
        omega
      · exact Entails.sepExists_intro (∃∗ s : State,
        if sf.brk = s.brk then emp else memMapped s.brk
          (if (updateSeqSt st).ctx.initDone = 0#32 then 8192 else 4096))
    · intro sf R _ ho
      rw [satisfies_pure_sepConj] at ho ⊢
      obtain ⟨hpot, hup, sz, hsz, hshort, hphys⟩ := ho.1
      have hpg := pageAlignUp_lt (req.toNat + 20)
      refine ⟨⟨Nat.le_of_eq hpot.symm, ?_⟩, ho.2⟩
      unfold rawMallocPhysicalBound
      omega

def rawMallocPotentialSpec [RlpRawPlaced] (st : MallocngSt) (bud : MallocngBudget)
    (γ : GhostName) (tp req : BitVec 64) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.tpidrEl0 = tp ∧ s0.readReg64 .x0 = req ∧
      MallocngCountIvsWF bud (dynamicRootRegions st) st ∧ req.toNat ≤ MallocngMaxAllocSize⌝ ∗
    MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl) s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704 ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl)
  post := fun _ s0 sf => ⌜RawMallocPotentialReturned bud.peakCount s0 sf⌝ ∗
    rawMallocRetainedPost γ tp s0.brkStart bud (dynamicRootRegions st) req.toNat s0 sf
  onOom := fun _ s0 sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound req.toNat bud.peakCount⌝

/-- Callable all-size actual malloc with its proved physical potential. -/
theorem raw_malloc_potential_ok [RlpRawPlaced] (st : MallocngSt) (bud : MallocngBudget)
    (γ : GhostName) (tp req : BitVec 64) :
    subroutine_ok (rawPC27.rebase rawPl27.base (fun _ => none)) rawPl27.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl (rawMallocPotentialSpec st bud γ tp req)) := by
  apply subroutine_ok_of_sepWP_init
  intro _ R s0 hpc hrun hm hal
  let Pre := MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704 ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl)
  let H := s0.tpidrEl0 = tp ∧ s0.readReg64 .x0 = req ∧
    MallocngCountIvsWF bud (dynamicRootRegions st) st ∧ req.toNat ≤ MallocngMaxAllocSize
  change s0.mem ⊨ ((⌜H⌝ ∗ Pre) ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝) ∗ R at hm
  have he : ((⌜H⌝ ∗ Pre) ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝) ∗ R =
      ⌜H⌝ ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝ ∗ (Pre ∗ R) := by ac_rfl
  rw [he, satisfies_pure_sepConj, satisfies_pure_sepConj] at hm
  obtain ⟨⟨htp, hx0, hc, hmax⟩, hcl, hm⟩ := hm
  refine ⟨Pre, hm, SepWP.mono (raw_malloc_potential s0 st bud γ tp req hc hmax htp hx0 hpc hrun hal hcl) ?_⟩
  rintro sf Q _ _ ⟨hp, hQ⟩
  refine ⟨?_, hp.1, hp.2.1⟩
  intro hmem
  exact Satisfies.mono (sepConj_mono_left (Entails.trans hQ (Entails.pure_right hp (Entails.refl _)))) hmem

/-- Invoke all-size actual malloc from any real standard-SVC program. -/
theorem raw_malloc_potential_call [RlpRawPlaced] (st : MallocngSt) (bud : MallocngBudget)
    (γ : GhostName) (tp req : BitVec 64)
    (hc : MallocngCountIvsWF bud (dynamicRootRegions st) st) (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (s0 : State) (hpc : s0.pc = rawPl27.base) (hrun : s0.status = .Running) (hal : s0.spAligned = true)
    (htp : s0.tpidrEl0 = tp) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP P (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl) s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704 ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl))
      (sepPostState (RawMallocPotentialReturned bud.peakCount s0)
        (rawMallocRetainedPost γ tp s0.brkStart bud (dynamicRootRegions st) req.toNat s0))
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound req.toNat bud.peakCount⌝) := by
  have hcall := MultiPlacedLib.subroutine_ok_of_block
    (by decide : 27 < alloyRlpTierCHeapMultiLib.blocks.length)
    (raw_malloc_potential_ok st bud γ tp req) hno hsvc
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp) hpc hrun hal rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, rawMallocPotentialSpec, htp, hx0, hc, hmax, hcl, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawMallocPotentialSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawMallocPotentialSpec] at hm
  · intro sf hpcf hrunf _ _
    simp only [MultiPlacedLib.withCodeLoaded, rawMallocPotentialSpec, sepConj_emp]
    apply SepWP.pure_elim; intro hp
    exact SepWP.done hpcf hrunf ⟨hp, Entails.refl _⟩
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, rawMallocPotentialSpec] using hm

end CaseStudies.AlloyRlp.Proofs.Raw
