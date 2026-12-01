module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSmallTryPotential

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Complete actual small malloc, all original size/coarse/head/slot cases
through real RET or terminal OOM. Physical-plus-RW potential is nondecreasing
on both outcomes; normal return owns the complete allocator caller post and
every extra mapping resource. No allocator-contract premise is used. -/
theorem raw_malloc_small_potential [RlpRawPlaced]
    (entry : State) (st : MallocngSt) (bud : MallocngBudget) (γ : GhostName) (tp req : BitVec 64)
    (ivs : List (BitVec 64 × Nat)) (hc : MallocngCountIvsWF bud ivs st)
    (hsmall : req.toNat ≤ 131051) (htp : entry.tpidrEl0 = tp) (hx0 : entry.readReg64 .x0 = req)
    (hpc : entry.pc = rawPl27.base) (hrun : entry.status = .Running) (hal : entry.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl entry.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (entry.readReg64 .lr) entry
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
        entry.brkStart entry.brk bud.liveCost bud.peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame entry 704 ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl))
      (sepPostState (RawMallocPotentialReturned bud.peakCount entry)
        (rawMallocRetainedPost γ tp entry.brkStart bud ivs req.toNat entry))
      (fun sf => ⌜physPlusRw entry ≤ physPlusRw sf ∧
        ∃ sc call, RawMallocSmallDispatch entry call req sc ∧ RawSlotRecursiveOom st call sf sc bud.peakCount⌝) := by
  have hSlow (sc : Nat) (s : State) (hpcS : s.pc = rawPl27.base + 756#64)
      (hrunS : s.status = .Running) (hd : RawMallocSmallDispatch entry s req sc) :=
    SepWP.mono (raw_malloc_slow_return entry s st bud γ tp req sc ivs hc hd hsmall hal htp hpcS hrunS)
      (fun _ _ _ _ h => h)
      (oom' := fun sf => ⌜physPlusRw entry ≤ physPlusRw sf ∧
        ∃ sc call, RawMallocSmallDispatch entry call req sc ∧ RawSlotRecursiveOom st call sf sc bud.peakCount⌝)
      (by
        intro sf R _ ho
        rw [satisfies_pure_sepConj] at ho ⊢
        obtain ⟨call, hdC, hOom⟩ := ho.1
        have hp := raw_slot_recursive_oom_potential hOom
        have hpC : physPlusRw call = physPlusRw entry := by
          simp only [physPlusRw, hdC.high.2.2, rwBytes_congr (fun a => congrFun hdC.perm a)]
        exact ⟨⟨by rwa [hpC] at hp, sc, call, hdC, hOom⟩, ho.2⟩)
  refine raw_malloc_small_dispatch entry st bud γ tp req (entry.readReg64 .lr) _ _
    hsmall hx0 hpc hrun hal hcl ?_ hSlow
  intro sc hAct s hpcS hrunS hd hx22
  exact raw_malloc_small_try_potential hc hsmall htp hal hpcS hrunS hd hx22 (hSlow sc)

end CaseStudies.AlloyRlp.Proofs.Raw
