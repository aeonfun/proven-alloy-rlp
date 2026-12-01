module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSmallTry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Internal small/medium malloc composition. All original entry guards,
size/class/coarse-class choices, null/empty availability paths and complete
available-slot returns are discharged. The sole remaining local execution
obligation is the real alloc_slot continuation at+756; it is not exported as
an assumption about Header::decode_raw. -/
theorem raw_malloc_small_return_of_slow [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (bud : MallocngBudget) (γ : GhostName) (tp req : BitVec 64)
    (ivs : List (BitVec 64 × Nat)) (oom : State → SepProp)
    (hcount : MallocngCountIvsWF bud ivs st)
    (hsmall : req.toNat ≤ 131051) (htp : s0.tpidrEl0 = tp)
    (hx0 : s0.readReg64 .x0 = req)
    (hpc : s0.pc = rawPl27.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem)
    (hSlow : ∀ (sc : Nat) (sf : State),
      sf.pc = rawPl27.base + 756#64 → sf.status = .Running →
      RawMallocSmallDispatch s0 sf req sc →
      SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (s0.readReg64 .lr) sf
        (rawMallocSmallStorage s0 st bud γ tp)
        (sepPostState (fun sf => RawMallocReturned s0 sf req.toNat bud.peakCount ivs)
          (fun sf => rawMallocSuccessPost γ tp s0.brkStart bud ivs req.toNat s0 sf)) oom) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704 ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl))
      (sepPostState (fun sf => RawMallocReturned s0 sf req.toNat bud.peakCount ivs)
        (fun sf => rawMallocSuccessPost γ tp s0.brkStart bud ivs req.toNat s0 sf)) oom := by
  refine raw_malloc_small_dispatch s0 st bud γ tp req (s0.readReg64 .lr) _ oom
    hsmall hx0 hpc hrun hsp hcl ?_ hSlow
  intro sc hAct sf hpcF hrunF hd hx22
  exact raw_malloc_small_try hcount hsmall htp hsp hpcF hrunF hd hx22 (hSlow sc)

end CaseStudies.AlloyRlp.Proofs.Raw
