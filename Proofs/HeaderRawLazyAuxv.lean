module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLazyRandom

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

theorem raw_auxv_flat_length (xs : List (BitVec 64 × BitVec 64)) :
    (xs.flatMap fun (t, v) => [t, v]).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ tl ih => simp [ih]; omega

/-- Exact ownership partition around AT_RANDOM and the terminating tag. -/
theorem raw_auxv_words_split (ptr rand nullVal : BitVec 64)
    (pre suf : List (BitVec 64 × BitVec 64)) :
    (ptr ↦₆₄* ((pre ++ [(25#64, rand)] ++ suf ++ [(0#64, nullVal)]).flatMap
      fun (t, v) => [t, v])) =
    (ptr ↦₆₄* (pre.flatMap fun (t, v) => [t, v])) ∗
      ((ptr + BitVec.ofNat 64 (16 * pre.length)) ↦₆₄ 25#64) ∗
      ((ptr + BitVec.ofNat 64 (16 * pre.length) + 8#64) ↦₆₄ rand) ∗
      ((ptr + BitVec.ofNat 64 (16 * (pre.length + 1))) ↦₆₄*
        (suf.flatMap fun (t, v) => [t, v])) ∗
      ((ptr + BitVec.ofNat 64 (16 * (pre.length + 1 + suf.length))) ↦₆₄ 0#64) ∗
      ((ptr + BitVec.ofNat 64 (16 * (pre.length + 1 + suf.length)) + 8#64) ↦₆₄ nullVal) := by
  have hnext : ptr + BitVec.ofNat 64 (16 * pre.length) + 8#64 + 8#64 =
      ptr + BitVec.ofNat 64 (16 * (pre.length + 1)) := by
    rw [show ptr + BitVec.ofNat 64 (16 * pre.length) + 8#64 + 8#64 =
      ptr + (BitVec.ofNat 64 (16 * pre.length) + BitVec.ofNat 64 16) by bv_arith,
      ← BitVec.ofNat_add, show 16 * pre.length + 16 = 16 * (pre.length + 1) by omega]
  have hend : ptr + BitVec.ofNat 64 (16 * (pre.length + 1)) +
      BitVec.ofNat 64 (8 * (2 * suf.length)) =
      ptr + BitVec.ofNat 64 (16 * (pre.length + 1 + suf.length)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show 16 * (pre.length + 1) + 8 * (2 * suf.length) =
        16 * (pre.length + 1 + suf.length) by omega]
  rw [List.append_assoc, List.append_assoc, List.flatMap_append,
    List.flatMap_append, List.flatMap_append, pointsToWords64_append,
    raw_auxv_flat_length, show 8 * (2 * pre.length) = 16 * pre.length by omega]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, pointsToWords64_cons, hnext]
  rw [pointsToWords64_append, raw_auxv_flat_length, hend]
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]

theorem raw_meta_cs23_trans {s0 sm sf : State}
    (h : Cs23Preserved s0 sm) (g : Cs23Preserved sm sf) : Cs23Preserved s0 sf := by
  rcases h with ⟨h23, h24, h25, h26, h27, h28, hv⟩
  rcases g with ⟨g23, g24, g25, g26, g27, g28, gv⟩
  exact ⟨g23.trans h23, g24.trans h24, g25.trans h25, g26.trans h26,
    g27.trans h27, g28.trans h28, gv.trans hv⟩

/-- Complete actual auxiliary-vector handling: arbitrary ordinary-tag
prefix, real AT_RANDOM copy through RET, arbitrary ordinary-tag suffix,
terminator, context commit and restoration of lazy-saved registers. -/
theorem raw_meta_lazy_auxv [RlpRawPlaced] (s0 : State)
    (ptr rand nullVal value old oldSecret ctx saved21 saved22 : BitVec 64)
    (oldFlag : BitVec 32) (pre suf : List (BitVec 64 × BitVec 64))
    (hpre : ∀ e ∈ pre, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hsuf : ∀ e ∈ suf, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hpc : s0.pc = rawPl25.base + 172#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = ptr) (hx19 : s0.readReg64 .x19 = 0#64)
    (hx21 : s0.readReg64 .x21 = s0.sp + 72#64)
    (hx22 : s0.readReg64 .x22 = rawPl25.ρ "__libc")
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let vector := ptr ↦₆₄*
      ((pre ++ [(25#64, rand)] ++ suf ++ [(0#64, nullVal)]).flatMap fun (t, v) => [t, v])
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 28#64) s0
      (vector ∗ ((s0.sp + 72#64) ↦₆₄ old) ∗ ((rand + 8#64) ↦₆₄ value) ∗
        ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗
        (ctx ↦₆₄ oldSecret) ∗ ((ctx + 8#64) ↦₃₂ oldFlag) ∗
        ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22))
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = saved21 ∧ sf.readReg64 .x22 = saved22 ∧
        Cs23Preserved s0 sf ∧ MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (vector ∗ ((s0.sp + 72#64) ↦₆₄ value) ∗ ((rand + 8#64) ↦₆₄ value) ∗
          ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗
          (ctx ↦₆₄ value) ∗ ((ctx + 8#64) ↦₃₂ 1#32) ∗
          ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22))) := by
  dsimp only
  rw [raw_auxv_words_split ptr rand nullVal pre suf]
  let tag := ptr + BitVec.ofNat 64 (16 * pre.length)
  let tail := ptr + BitVec.ofNat 64 (16 * (pre.length + 1))
  let term := ptr + BitVec.ofNat 64 (16 * (pre.length + 1 + suf.length))
  let common := (ctx ↦₆₄ oldSecret) ∗ ((ctx + 8#64) ↦₃₂ oldFlag) ∗
    ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22)
  have hp := raw_meta_auxv_scan pre hpre s0 ptr 0 hpc hrun hx0 (by simpa using hx19)
  simp only [Nat.mul_zero, BitVec.add_zero] at hp
  refine SepWP.bind_sepPost hp (F :=
    (tag ↦₆₄ 25#64) ∗ ((tag + 8#64) ↦₆₄ rand) ∗
      (tail ↦₆₄* (suf.flatMap fun (t, v) => [t, v])) ∗
      (term ↦₆₄ 0#64) ∗ ((term + 8#64) ↦₆₄ nullVal) ∗
      ((s0.sp + 72#64) ↦₆₄ old) ∗ ((rand + 8#64) ↦₆₄ value) ∗
      ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗ common) (by dsimp [tag, tail, term, common]; sep_entail) ?_
  intro s1 hpc1 hrun1 ⟨hst1, hi1⟩
  rcases hst1 with ⟨hsp1, h01, h201, h211, h221, hcs1, hproc1, hbrk1, hmem1, hphys1⟩
  have hcl1 : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s1.mem := by rwa [hmem1]
  have hspA1 : s1.spAligned = true := by simpa only [State.spAligned, hsp1] using hsp
  have hc := raw_meta_lazy_random_copy s1 ptr rand old value pre.length hpc1 hrun1 hspA1
    (h01.trans hx0) (by simpa using hi1) (by rw [h211, hx21, hsp1])
    (h221.trans hx22) hcl1
  simp only [hsp1] at hc
  refine SepWP.bind_sepPost hc (F :=
    (ptr ↦₆₄* (pre.flatMap fun (t, v) => [t, v])) ∗
      (tail ↦₆₄* (suf.flatMap fun (t, v) => [t, v])) ∗
      (term ↦₆₄ 0#64) ∗ ((term + 8#64) ↦₆₄ nullVal) ∗ common)
    (by dsimp [tag]; sep_entail) ?_
  intro s2 hpc2 hrun2
    ⟨hsp2, h02, hi2, h202, h212, h222, hcs2, hproc2, hbrk2, hperm2,
      hphys2, hpot2, hup2, hcl2⟩
  have hs := raw_meta_auxv_scan suf hsuf s2 ptr (pre.length + 1) hpc2 hrun2 h02 hi2
  refine SepWP.bind_sepPost hs (F :=
    (ptr ↦₆₄* (pre.flatMap fun (t, v) => [t, v])) ∗
      (tag ↦₆₄ 25#64) ∗ ((tag + 8#64) ↦₆₄ rand) ∗
      (term ↦₆₄ 0#64) ∗ ((term + 8#64) ↦₆₄ nullVal) ∗
      ((s0.sp + 72#64) ↦₆₄ value) ∗ ((rand + 8#64) ↦₆₄ value) ∗
      ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗ common)
    (by dsimp [tag, tail]; sep_entail) ?_
  intro s3 hpc3 hrun3 ⟨hst3, hi3⟩
  rcases hst3 with ⟨hsp3, h03, h203, h213, h223, hcs3, hproc3, hbrk3, hmem3, hphys3⟩
  have hsp30 : s3.sp = s0.sp := hsp3.trans hsp2
  have hspA3 : s3.spAligned = true := by simpa only [State.spAligned, hsp30] using hsp
  have hcl3 : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s3.mem := by rwa [hmem3]
  have hf := raw_meta_lazy_finish s3 ptr ctx value oldSecret oldFlag
    (pre.length + 1 + suf.length) saved21 saved22 hpc3 hrun3 hspA3
    (h03.trans h02) hi3 (by rw [h203, h202, h201]; exact hctx) hcl3
  simp only [hsp30] at hf
  refine SepWP.done_sepPost hf (F :=
    (ptr ↦₆₄* (pre.flatMap fun (t, v) => [t, v])) ∗
      (tag ↦₆₄ 25#64) ∗ ((tag + 8#64) ↦₆₄ rand) ∗
      (tail ↦₆₄* (suf.flatMap fun (t, v) => [t, v])) ∗
      ((term + 8#64) ↦₆₄ nullVal) ∗ ((rand + 8#64) ↦₆₄ value) ∗
      ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr))
    (by dsimp [common, term]; sep_entail) ?_ ?_
  · intro sf _ _
      ⟨hspF, _, h20F, h21F, h22F, hcsF, hprocF, hbrkF, hpermF, hphysF,
        hpotF, hupF, hclF⟩
    have hperm : sf.mem.perm = s0.mem.perm := by rw [hpermF, hmem3, hperm2, hmem1]
    have hphys : sf.physMemAvail = s0.physMemAvail :=
      hphysF.trans (hphys3.trans (hphys2.trans hphys1))
    refine ⟨hspF, h20F.trans (h203.trans (h202.trans h201)), h21F, h22F,
      raw_meta_cs23_trans hcs1 (raw_meta_cs23_trans hcs2 (raw_meta_cs23_trans hcs3 hcsF)),
      procPreserved_trans hproc1 (procPreserved_trans hproc2 (procPreserved_trans hproc3 hprocF)),
      hbrkF.trans (hbrk3.trans (hbrk2.trans hbrk1)), hperm, hphys, ?_,
      heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a), hclF⟩
    simp only [physPlusRw, hphys, rwBytes_congr (fun a => congrFun hperm a)]
  · dsimp [tag, tail, term]
    sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
