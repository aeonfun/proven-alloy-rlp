module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFirstError
public import CaseStudies.AlloyRlp.Proofs.NestedChildStep
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8LoopCleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A failed first scalar returns without touching the allocator, with the
same scratch/environment shape as an allocated-error return. Exact VM
preservation supplies the no-orphan post without an allocator-success premise. -/
theorem nestedChild_first_error_env [RlpTierCHeapPlaced] {J : MallocngIface}
    (γ : GhostName)
    (entry s0 : State) (first : UInt8) (tail : List UInt8) (p out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64)
    (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (_hx22 : s0.readReg64 .x22 = 0#64) (hx19 : s0.readReg64 .x19 = 1#64)
    (hx0 : s0.readReg64 .x0 = out) (hx21 : s0.readReg64 .x21 = out)
    (hx23 : s0.readReg64 .x23 = entry.readReg64 .x23)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((nestedChildLoopMemory J γ s0.sp p 1#64 0 [] (first :: tail) ∗
        MallocngEnv J γ A tp brkStart b ivs s0) ∗
        memRegion (s0.sp + 40#64) 40 ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32)
      (fun sf Q => sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧
        ∃ index : Nat, index < 10 ∧ heapU8ErrorCode index = e.code ∧
          (Q ⊢ inputBytes p (first :: tail) ∗ memRegion s0.sp 128 ∗
            nestedChildErr out (BitVec.ofNat 64 index) ∗
            MallocngPostEnv J γ A tp brkStart b ivs s0 sf ∗ stackFrameAt s0.sp 1120)) := by
  dsimp only
  have hp := SepWP.lift_noSyscalls
    (prog := nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedChild_first_error entry s0 first tail p out e he hb hfit hpc hrun hsp hfp hx8
      hx19 hx0 hx21 hx23 hx24 hx25 hx26 hx27 hx28 hv hcl)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧ sf.sp = s0.sp + 128#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (∃∗ index : Nat, ⌜index < 10 ∧ heapU8ErrorCode index = e.code⌝ ∗
          inputBytes p (first :: tail) ∗ memRegion s0.sp 128 ∗ nestedChildErr out (BitVec.ofNat 64 index))) :=
    SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  refine SepWP.bind_sepPost hp'
    (F := MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
      (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗ stackFrameAt s0.sp 1120) ?_ ?_
  · unfold nestedChildLoopMemory nestedChildGrowOld
    simp only [↓reduceIte, emp_sepConj]
    rw [heapU8_growth_scratch s0.sp]
    unfold inputBytes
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
    exact Entails.trans (by sep_entail)
      (Entails.trans (sepConj_mono_right (P := inputBytes p (first :: tail) ∗ memRegion s0.sp 128 ∗
        nestedChildErr out (BitVec.ofNat 64 index) ∗ stackFrameAt s0.sp 1120) he) (by sep_entail))

end CaseStudies.AlloyRlp.Proofs
