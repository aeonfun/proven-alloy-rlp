module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocLargeEnvInvoke

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Actual large malloc invoked in the decoder's real program at block22,
with the reviewed1024-byte allocator stack. The unused320 bytes remain
owned beside the complete allocation/post-environment and brk token. -/
theorem raw_malloc_large_decoder_call [RlpRawPlaced] (bud : MallocngBudget) (γ : GhostName)
    (tp brkStart req : BitVec 64) (ivs : List (BitVec 64 × Nat))
    (hlarge : 131051 < req.toNat) (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (s0 : State) (hpc : s0.pc = rawMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (rawAllocatorAddrs rawMpl)
        tp brkStart bud ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => ∃ st : MallocngSt, MallocngCountIvsWF bud ivs st ∧
        RawMallocLargeStable s0 sf st bud req ∧
        (Q ⊢ rawMallocLargeEnvStorage s0 sf bud γ tp brkStart req ivs
          (updateSeqSt st).ctx.initDone ∗ stackFrameAt (s0.sp - 704#64) 320))
      (fun sf => ⌜RawMallocLargeOom s0 sf req bud.peakCount⌝) := by
  have hc := raw_malloc_large_env_call bud γ tp brkStart req ivs hlarge hmax
    (rawPC16.rebase rawPl16.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    s0 hpc hrun hsp hx0 hcl
  have hs : stackFrameAt s0.sp mallocngStackBytes =
      stackFrame s0 704 ∗ stackFrameAt (s0.sp - 704#64) 320 := by
    change stackFrameAt s0.sp (704 + 320) = _
    rw [stackFrameAt_split s0.sp 704 320, stackFrameAt_eq_memRegion _ 704 (by decide)]
  rw [hs, ← sepConj_assoc]
  refine heapVecU8_seq_frame hc (F := stackFrameAt (s0.sp - 704#64) 320) ?_
  intro sf Q hpcf hrunf ⟨st, hcount, hp, hQ⟩
  apply SepWP.done hpcf hrunf
  exact ⟨st, hcount, hp, sepConj_mono_left hQ⟩

/-- Transfer an earlier decoder-entry RW cover across the complete actual
large call once its exact resulting no-orphan environment is opened. -/
theorem raw_malloc_large_call_history [RlpRawPlaced]
    {initial s0 sf : State} {st : MallocngSt} {bud : MallocngBudget} {req : BitVec 64}
    {ivs ivsf : List (BitVec 64 × Nat)}
    (hcount : MallocngCountIvsWF bud ivs st)
    (hstable : RawMallocLargeStable s0 sf st bud req)
    (hcover : HeapRwCover initial.mem s0.mem ivs)
    (hno : MallocngNoOrphanMappings ivs ivsf s0.mem sf.mem) :
    HeapRwCover initial.mem sf.mem ivsf := by
  have hup : HeapRwUpgrade s0.mem sf.mem ivs := by
    rw [hcount.2.2.1]
    exact hstable.2.2.2.2.2.2.1
  exact heapRwCover_post initial.mem s0.mem sf.mem ivs ivsf hcover hup hno

end CaseStudies.AlloyRlp.Proofs.Raw
