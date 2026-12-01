module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLazyAuxv

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete lazy initialization from its real branch entry through the
common metadata dispatch, including both libc linker encodings, arbitrary
auxv scans, the actual random-word copy and the context stores. -/
theorem raw_meta_lazy_initialize [RlpRawPlaced] (s0 : State)
    (ptr rand nullVal value old oldSecret ctx : BitVec 64) (oldFlag : BitVec 32)
    (pre suf : List (BitVec 64 × BitVec 64))
    (hpre : ∀ e ∈ pre, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hsuf : ∀ e ∈ suf, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hpc : s0.pc = rawPl25.base + 92#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let vector := ptr ↦₆₄*
      ((pre ++ [(25#64, rand)] ++ suf ++ [(0#64, nullVal)]).flatMap fun (t, v) => [t, v])
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 28#64) s0
      ((memRegion (s0.sp + 32#64) 16 ∗ ((s0.sp + 72#64) ↦₆₄ old) ∗
          ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr)) ∗
        (vector ∗ ((rand + 8#64) ↦₆₄ value) ∗
          (ctx ↦₆₄ oldSecret) ∗ ((ctx + 8#64) ↦₃₂ oldFlag)))
      (sepPost (fun sf => sf.sp = s0.sp ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ Cs21Preserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((s0.sp + 32#64) ↦₆₄ s0.readReg64 .x21) ∗
          ((s0.sp + 40#64) ↦₆₄ s0.readReg64 .x22) ∗
          ((s0.sp + 72#64) ↦₆₄ value) ∗
          ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗
          vector ∗ ((rand + 8#64) ↦₆₄ value) ∗
          (ctx ↦₆₄ value) ∗ ((ctx + 8#64) ↦₃₂ 1#32))) := by
  dsimp only
  refine heapVecU8_seq_frame (raw_meta_lazy_prefix s0 ptr old hpc hrun hsp hfp hcl) ?_
  intro sm Q hpcm hrunm
    ⟨⟨hspM, hfpM, h0M, h19M, h20M, h21M, h22M, hcsM, hprocM, hbrkM,
      hpermM, hphysM, hpotM, hupM, hclM⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  have hspAM : sm.spAligned = true := by simpa only [State.spAligned, hspM] using hsp
  have ha := raw_meta_lazy_auxv sm ptr rand nullVal value
    ((s0.sp + 72#64) * 1103515245#64) oldSecret ctx (s0.readReg64 .x21)
    (s0.readReg64 .x22) oldFlag pre suf hpre hsuf hpcm hrunm hspAM
    h0M h19M (by rw [h21M, hspM]) h22M (by rw [h20M]; exact hctx) hclM
  simp only [hspM] at ha
  refine SepWP.done_sepPost ha (F := emp) (by sep_entail) ?_ (by sep_entail)
  intro sf _ _
    ⟨hspF, h20F, h21F, h22F, hcsF, hprocF, hbrkF, hpermF, hphysF,
      hpotF, hupF, hclF⟩
  have hperm : sf.mem.perm = s0.mem.perm := hpermF.trans hpermM
  have hphys : sf.physMemAvail = s0.physMemAvail := hphysF.trans hphysM
  refine ⟨hspF, h20F.trans h20M, ⟨h21F, h22F, raw_meta_cs23_trans hcsM hcsF⟩,
    procPreserved_trans hprocM hprocF, hbrkF.trans hbrkM, hperm, hphys,
    hpotF.trans hpotM, heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a), hclF⟩

/-- Complete actual uninitialized metadata entry through lazy
initialization to common dispatch. The whole original 80-byte stack frame
is retained, with the four true prologue saves pinned and the remaining
48 bytes recovered. No incoming argument-register or flag premise. -/
theorem raw_meta_lazy_initialized_entry [RlpRawPlaced] (s0 : State)
    (ptr rand nullVal value oldSecret : BitVec 64)
    (pre suf : List (BitVec 64 × BitVec 64))
    (hpre : ∀ e ∈ pre, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hsuf : ∀ e ∈ suf, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let ctx := rawPl25.ρ "__malloc_context"
    let vector := ptr ↦₆₄*
      ((pre ++ [(25#64, rand)] ++ suf ++ [(0#64, nullVal)]).flatMap fun (t, v) => [t, v])
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 28#64) s0
      ((((ctx + 8#64) ↦₃₂ 0#32) ∗ stackFrame s0 80) ∗
        ((ctx ↦₆₄ oldSecret) ∗ ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗
          vector ∗ ((rand + 8#64) ↦₆₄ value)))
      (sepPost (fun sf => sf.sp = s0.sp - 80#64 ∧
        sf.readReg64 .x20 + lo12Of ctx = ctx ∧ Cs21Preserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (rawMetaFastSaved (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 48#64) 48 ∗
          (ctx ↦₆₄ value) ∗ ((ctx + 8#64) ↦₃₂ 1#32) ∗
          ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗ vector ∗
          ((rand + 8#64) ↦₆₄ value))) := by
  dsimp only
  refine heapVecU8_seq_frame (raw_meta_lazy_entry s0 hpc hrun hsp hcl) ?_
  intro sm Q hpcm hrunm
    ⟨⟨hspM, hfpM, hctxM, hcsM, hprocM, hbrkM, hpermM, hphysM,
      hpotM, hupM, hclM⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  have hsplit : memRegion (s0.sp - 48#64) 48 =
      memRegion (s0.sp - 48#64) 16 ∗ memRegion (s0.sp - 32#64) 24 ∗
        (∃∗ old : BitVec 64, (s0.sp - 8#64) ↦₆₄ old) := by
    rw [show (48 : Nat) = 16 + 32 by rfl, memRegion_split _ 16 32 (by decide),
      show s0.sp - 48#64 + BitVec.ofNat 64 16 = s0.sp - 32#64 by bv_arith,
      show (32 : Nat) = 24 + 8 by rfl, memRegion_split _ 24 8 (by decide),
      show s0.sp - 32#64 + BitVec.ofNat 64 24 = s0.sp - 8#64 by bv_arith,
      memRegion_eight]
  conv => arg 4; rw [hsplit]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro old
  have hspAM : sm.spAligned = true := by
    rw [State.spAligned, hspM]
    exact spAligned_sub s0.sp 80#64 hsp
  have hi := raw_meta_lazy_initialize sm ptr rand nullVal value old oldSecret
    (rawPl25.ρ "__malloc_context") 0#32 pre suf hpre hsuf hpcm hrunm hspAM
    (hfpM.trans hspM.symm) hctxM hclM
  have ha32 : sm.sp + 32#64 = s0.sp - 48#64 := by rw [hspM]; bv_arith
  have ha40 : sm.sp + 40#64 = s0.sp - 40#64 := by rw [hspM]; bv_arith
  have ha72 : sm.sp + 72#64 = s0.sp - 8#64 := by rw [hspM]; bv_arith
  simp only [ha32, ha40, ha72] at hi
  refine SepWP.done_sepPost hi
    (F := rawMetaFastSaved (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 32#64) 24)
    (by sep_entail) ?_ ?_
  · intro sf _ _
      ⟨hspF, h20F, hcsF, hprocF, hbrkF, hpermF, hphysF, hpotF, hupF, hclF⟩
    have hperm : sf.mem.perm = s0.mem.perm := hpermF.trans hpermM
    refine ⟨hspF.trans hspM, by rw [h20F]; exact hctxM, ?_,
      procPreserved_trans hprocM hprocF, hbrkF.trans hbrkM, hperm,
      hphysF.trans hphysM, hpotF.trans hpotM,
      heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a), hclF⟩
    rcases hcsM with ⟨h21, h22, hcs⟩
    rcases hcsF with ⟨g21, g22, gcs⟩
    exact ⟨g21.trans h21, g22.trans h22, raw_meta_cs23_trans hcs gcs⟩
  · rw [hsplit, show (16 : Nat) = 8 + 8 by rfl,
      memRegion_split (s0.sp - 48#64) 8 8 (by decide),
      show s0.sp - 48#64 + BitVec.ofNat 64 8 = s0.sp - 40#64 by bv_arith]
    simp only [memRegion_eight]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Entails.sepExists_right value ?_
    refine Entails.sepExists_right (sm.readReg64 .x22) ?_
    refine Entails.sepExists_right (sm.readReg64 .x21) ?_
    sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
