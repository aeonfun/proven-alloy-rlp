module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocLargeReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Actual large malloc preserves the ABI and retains its exact physical,
RW, promotion and fresh-mapping accounting. -/
def RawMallocLargeStable [RlpRawPlaced] (s0 sf : State) (st : MallocngSt)
    (bud : MallocngBudget) (req : BitVec 64) : Prop :=
  sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
  physPlusRw s0 ≤ physPlusRw sf ∧
  s0.physMemAvail ≤ sf.physMemAvail + pageAlignUp (req.toNat + 20) +
    4096 + allocMetaPlacedByteBound bud.peakCount ∧
  rwBytes sf.mem ≤ rwBytes s0.mem + pageAlignUp (req.toNat + 20) +
    4096 + allocMetaPlacedByteBound bud.peakCount ∧
  HeapRwUpgrade s0.mem sf.mem (dynamicRootRegions st) ∧
  MallocngMappedDelta 2 (pageAlignUp (req.toNat + 20) +
    allocMetaPlacedByteBound bud.peakCount) s0.mem sf.mem ∧
  alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem

/-- All resources returned by actual large malloc, including its extra
accepted-brk token. No mapping authority is discarded at the call boundary. -/
def rawMallocLargeStorage [RlpRawPlaced] (s0 sf : State) (st : MallocngSt)
    (bud : MallocngBudget) (γ : GhostName) (tp req : BitVec 64) : SepProp :=
  rawMallocSuccessPost γ tp s0.brkStart bud (dynamicRootRegions st) req.toNat s0 sf ∗
  ∃∗ sc : State, if sf.brk = sc.brk then emp else memMapped sc.brk
    (if (updateSeqSt st).ctx.initDone = 0#32 then 8192 else 4096)

/-- Internal large-case callable contract. Its size/count facts are part of
the concrete allocator precondition, discharged inside the eventual malloc
case split; this is not an alternate raw decoder contract. -/
def rawMallocLargeSpec [RlpRawPlaced] (st : MallocngSt) (bud : MallocngBudget)
    (γ : GhostName) (tp req : BitVec 64) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.tpidrEl0 = tp ∧ s0.readReg64 .x0 = req ∧
      MallocngCountIvsWF bud (dynamicRootRegions st) st ∧
      131051 < req.toNat ∧ req.toNat ≤ MallocngMaxAllocSize⌝ ∗
    MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704 ∗
    MallocngRoTablesA (rawAllocatorAddrs rawMpl)
  post := fun _ s0 sf => ⌜RawMallocLargeStable s0 sf st bud req⌝ ∗
    rawMallocLargeStorage s0 sf st bud γ tp req
  onOom := fun _ s0 sf => ⌜RawMallocLargeOom s0 sf req bud.peakCount⌝

/-- The complete large malloc is callable with no allocator-contract
premise, proved directly over all retained instructions and real SVCs. -/
theorem raw_malloc_large_ok [RlpRawPlaced] (st : MallocngSt) (bud : MallocngBudget)
    (γ : GhostName) (tp req : BitVec 64) :
    subroutine_ok (rawPC27.rebase rawPl27.base (fun _ => none)) rawPl27.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl (rawMallocLargeSpec st bud γ tp req)) := by
  apply subroutine_ok_of_sepWP_init
  intro _ R s0 hpc hrun hm hsp
  let P := MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704 ∗
    MallocngRoTablesA (rawAllocatorAddrs rawMpl)
  let H := s0.tpidrEl0 = tp ∧ s0.readReg64 .x0 = req ∧
    MallocngCountIvsWF bud (dynamicRootRegions st) st ∧
    131051 < req.toNat ∧ req.toNat ≤ MallocngMaxAllocSize
  change s0.mem ⊨ ((⌜H⌝ ∗ P) ∗
    ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝) ∗ R at hm
  have he : ((⌜H⌝ ∗ P) ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝) ∗ R =
    ⌜H⌝ ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝ ∗ (P ∗ R) := by ac_rfl
  rw [he, satisfies_pure_sepConj, satisfies_pure_sepConj] at hm
  obtain ⟨⟨htp, hx0, hcount, hlarge, hmax⟩, hcl, hm⟩ := hm
  refine ⟨P, hm, SepWP.mono (raw_malloc_large_return s0 st bud γ tp req
    hcount hlarge hmax hx0 hpc hrun hsp htp hcl) ?_⟩
  intro sf Q _ _ ⟨hp, hQ⟩
  refine ⟨?_, hp.1, hp.2.1⟩
  intro hmem
  exact Satisfies.mono (sepConj_mono_left (Entails.trans hQ
    (Entails.pure_right hp (Entails.refl _)))) hmem

/-- Transport to any actual hook-free caller with the standard SVC handler,
using loading of the real Tier C block, without a whole-stock placement. -/
theorem raw_malloc_large_cross [RlpRawPlaced] (st : MallocngSt) (bud : MallocngBudget)
    (γ : GhostName) (tp req : BitVec 64) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard) :
    subroutine_ok P rawPl27.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl (rawMallocLargeSpec st bud γ tp req)) :=
  MultiPlacedLib.subroutine_ok_of_block (by decide : 27 < alloyRlpTierCHeapMultiLib.blocks.length)
    (raw_malloc_large_ok st bud γ tp req) hno hsvc

/-- Actual invocation with complete accounting and exact retained resources.
The caller only supplies the original concrete heap/count and large case. -/
theorem raw_malloc_large_call [RlpRawPlaced] (st : MallocngSt) (bud : MallocngBudget)
    (γ : GhostName) (tp req : BitVec 64)
    (hCount : MallocngCountIvsWF bud (dynamicRootRegions st) st)
    (hlarge : 131051 < req.toNat) (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (s0 : State) (hpc : s0.pc = rawPl27.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP P (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704 ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl))
      (sepPostState (fun sf => RawMallocLargeStable s0 sf st bud req)
        (fun sf => rawMallocLargeStorage s0 sf st bud γ tp req))
      (fun sf => ⌜RawMallocLargeOom s0 sf req bud.peakCount⌝) := by
  have hcall := raw_malloc_large_cross st bud γ tp req P hno hsvc
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, rawMallocLargeSpec, htp, hx0,
      hCount, hlarge, hmax, hcl, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawMallocLargeSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawMallocLargeSpec] at hm
  · intro sf hpcf hrunf _ _
    simp only [MultiPlacedLib.withCodeLoaded, rawMallocLargeSpec, sepConj_emp]
    apply SepWP.pure_elim; intro hp
    apply SepWP.done hpcf hrunf
    exact ⟨hp, Entails.refl _⟩
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, rawMallocLargeSpec] using hm

end CaseStudies.AlloyRlp.Proofs.Raw
