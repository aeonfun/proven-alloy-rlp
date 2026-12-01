module

public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderNoalloc
public import CaseStudies.AlloyRlp.Proofs.NestedChildStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every reviewed header failure returns from the actual child with the
original input, complete helper/allocator scratch, unchanged budget and a
no-orphan post environment. No allocation call or allocator premise is needed. -/
theorem nestedChild_header_noalloc_env [RlpTierCHeapPlaced] (J : MallocngIface) (γ : GhostName)
    (s0 : State) (bytes : List UInt8) (e : DecodeError) (he : decodeBytesList bytes = .error e)
    (p out slice tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ index : Nat, index < 10 ∧ heapU8ErrorCode index = e.code ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗
            nestedChildErr out (BitVec.ofNat 64 index) ∗ memRegion slice 16 ∗
            MallocngPostEnv J γ A tp brkStart b ivs s0 sf ∗
            stackFrameAt (s0.sp - 224#64) mallocngStackBytes)) := by
  dsimp only
  have hp := SepWP.lift_noSyscalls
    (prog := nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedChild_header_noalloc s0 bytes e he p out slice hb hpc hrun hsp hx0 hx1)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (∃∗ index : Nat, ⌜index < 10 ∧ heapU8ErrorCode index = e.code⌝ ∗
          inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out (BitVec.ofNat 64 index) ∗ memRegion slice 16)) :=
    SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  refine SepWP.bind_sepPost hp'
    (F := memRegion (s0.sp - 224#64) 96 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 224#64) mallocngStackBytes) ?_ ?_
  · rw [memRegion_split_sub s0.sp 224 96 128]
    sep_entail
  · intro sf hpcf hrunf hret
    rcases hret with ⟨hvmf, hspf, hcsf, hprocf⟩
    simp only [sepExists_sepConj_left]
    apply SepWP.exists_elim
    intro index
    simp only [sepConj_assoc]
    apply SepWP.pure_elim
    intro hindex
    refine SepWP.done hpcf hrunf ⟨hspf, hcsf, hprocf, index, hindex.1, hindex.2, ?_⟩
    have he := heapVecU8_env_to_post J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart b ivs s0 sf hprocf hvmf.2.2.1 hvmf.2.1
    exact Entails.trans (by rw [memRegion_split_sub s0.sp 224 96 128]; sep_entail)
      (Entails.trans (sepConj_mono_right (P := inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗
        nestedChildErr out (BitVec.ofNat 64 index) ∗ memRegion slice 16 ∗
        stackFrameAt (s0.sp - 224#64) mallocngStackBytes) he) (by sep_entail))

end CaseStudies.AlloyRlp.Proofs
