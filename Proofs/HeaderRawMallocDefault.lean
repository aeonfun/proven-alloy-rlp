module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocLargeInvoke

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches raw 22 alloyRlpTierCHeapMultiLib RlpRawPlaced 1 rebase rho sub [0 → 0]

@[simp, arm64_norm, wp_norm] theorem raw_malloc_impl_target [RlpRawPlaced] :
    rawPl22.base + (rawPl22.ρ "__libc_malloc_impl" - rawPl22.base) = rawPl27.base := by
  have hl : lookupBlockSym "__libc_malloc_impl" alloyRlpTierCHeapMultiLib.blocks = some (27, 0) := by decide
  have ha : rawPl22.ρ "__libc_malloc_impl" = rawPl27.base := by
    simp [rawPl22, rawPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The actual default_malloc entry is a real tail branch into the complete
large malloc proof. Registers, heap, stack and accounting retain their
original caller indexing; no successful allocator return is assumed. -/
theorem raw_malloc_default_large [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (bud : MallocngBudget) (γ : GhostName) (tp req : BitVec 64)
    (hCount : MallocngCountIvsWF bud (dynamicRootRegions st) st)
    (hlarge : 131051 < req.toNat) (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = rawPl22.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC22.rebase rawPl22.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704 ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl))
      (sepPostState (fun sf => RawMallocLargeStable s0 sf st bud req)
        (fun sf => rawMallocLargeStorage s0 sf st bud γ tp req))
      (fun sf => ⌜RawMallocLargeOom s0 sf req bud.peakCount⌝) := by
  wp_step
  exact raw_malloc_large_call st bud γ tp req hCount hlarge hmax
    (rawPC22.rebase rawPl22.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    (s0.setPC rawPl27.base) rfl hrun hsp htp hx0 hcl

end CaseStudies.AlloyRlp.Proofs.Raw
