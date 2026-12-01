module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaCopy

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Only the tag words read by the actual scan. Value words and all outside
memory may remain in the arbitrary separating frame. -/
def tierCMetaAuxvTags (auxv offset : BitVec 64) : List (BitVec 64) → SepProp
  | [] => emp
  | tag :: tags => ((auxv + offset) ↦₆₄ tag) ∗ tierCMetaAuxvTags auxv (offset + 16#64) tags

/-- Arbitrarily many original auxv skip iterations, preserving every tag,
value frame, process/VM field and all callee-saved registers except the exact
loop offset. No syscall policy, allocator premise or numeric no-wrap premise. -/
theorem tierCAllocatorVm_meta_auxv_skips [RlpTierCHeapPlaced]
    (tags : List (BitVec 64)) (htags : ∀ tag ∈ tags, tag ≠ 0#64 ∧ tag ≠ 25#64) :
    ∀ (s0 : State) (auxv offset : BitVec 64),
    s0.pc = tierCMetaInitPl25.base + 172#64 → s0.status = .Running →
    s0.readReg64 .x0 = auxv → s0.readReg64 .x19 = offset →
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 172#64) s0 (tierCMetaAuxvTags auxv offset tags)
      (sepPost (fun sf => sf.readReg64 .x0 = auxv ∧
        sf.readReg64 .x19 = offset + BitVec.ofNat 64 (16 * tags.length) ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x19 (offset + BitVec.ofNat 64 (16 * tags.length))) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (tierCMetaAuxvTags auxv offset tags)) := by
  induction tags with
  | nil =>
    intro s0 auxv offset hpc hrun hx0 hx19
    apply SepWP.done hpc hrun
    refine ⟨?_, Entails.refl _⟩
    simp [CalleeSavedPreserved, MallocngProcPreserved, arm64_norm, hx0, hx19]
  | cons tag tags ih =>
    intro s0 auxv offset hpc hrun hx0 hx19
    obtain ⟨hz, hr⟩ := htags tag (by simp)
    have htail : ∀ t ∈ tags, t ≠ 0#64 ∧ t ≠ 25#64 :=
      fun t ht => htags t (List.mem_cons_of_mem _ ht)
    have hoff : (offset + 16#64) + BitVec.ofNat 64 (16 * tags.length) =
        offset + BitVec.ofNat 64 (16 * (tag :: tags).length) := by
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
      bv_arith
    change SepWP _ _ _ (((auxv + offset) ↦₆₄ tag) ∗ tierCMetaAuxvTags auxv (offset + 16#64) tags) _
    refine SepWP.bind_sepPost
      (tierCAllocatorVm_meta_auxv_skip s0 auxv offset tag hz hr hpc hrun hx0 hx19)
      (F := tierCMetaAuxvTags auxv (offset + 16#64) tags) (Entails.refl _) ?_
    intro sm hpcm hrunm hm
    rcases hm with ⟨h0m, h19m, hspm, hcsm, hprocm, hmemm, hphysm, hbrkm⟩
    have hloop := ih htail sm auxv (offset + 16#64) hpcm hrunm h0m h19m
    refine SepWP.done_sepPost hloop (F := ((auxv + offset) ↦₆₄ tag)) (by sep_entail) ?_
      (by change tierCMetaAuxvTags auxv (offset + 16#64) tags ∗ ((auxv + offset) ↦₆₄ tag) ⊢ _;
          change _ ⊢ ((auxv + offset) ↦₆₄ tag) ∗ tierCMetaAuxvTags auxv (offset + 16#64) tags;
          sep_entail)
    intro sf hpcf hrunf hf
    rcases hf with ⟨h0f, h19f, hspf, hcsf, hprocf, hmemf, hphysf, hbrkf⟩
    have hcsPrefix : CalleeSavedPreserved
        (s0.writeReg64 .x19 ((offset + 16#64) + BitVec.ofNat 64 (16 * tags.length)))
        (sm.writeReg64 .x19 ((offset + 16#64) + BitVec.ofNat 64 (16 * tags.length))) := by
      simp only [CalleeSavedPreserved, arm64_norm] at hcsm ⊢
      exact hcsm.2
    have hcs := CalleeSavedPreserved.trans hcsPrefix hcsf
    rw [hoff] at hcs
    refine ⟨h0f, h19f.trans hoff, hspf.trans hspm, hcs, ?_,
      hmemf.trans hmemm, hphysf.trans hphysm, hbrkf.trans hbrkm⟩
    rcases hprocm with ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩
    rcases hprocf with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩
    exact ⟨hf1.trans hm1, hf2.trans hm2, hf3.trans hm3, hf4.trans hm4,
      hf5.trans hm5, hf6.trans hm6, hf7.trans hm7⟩

/-- Value words of the real 16-byte auxv entries; the scan leaves all of them
in its separating frame. -/
def tierCMetaAuxvValues (auxv offset : BitVec 64) : List (BitVec 64) → SepProp
  | [] => emp
  | value :: values => ((auxv + offset + 8#64) ↦₆₄ value) ∗
      tierCMetaAuxvValues auxv (offset + 16#64) values

/-- Exact split of the original interleaved auxv words into the tag cells
read by the loop and the untouched value-word frame. -/
theorem tierCAllocatorVm_meta_auxv_words (auxv offset : BitVec 64)
    (entries : List (BitVec 64 × BitVec 64)) :
    ((auxv + offset) ↦₆₄* (entries.flatMap fun e => [e.1, e.2])) =
      tierCMetaAuxvTags auxv offset (entries.map Prod.fst) ∗
        tierCMetaAuxvValues auxv offset (entries.map Prod.snd) := by
  induction entries generalizing offset with
  | nil => simp [tierCMetaAuxvTags, tierCMetaAuxvValues, pointsToWords64_nil]
  | cons entry entries ih =>
    have ha : auxv + offset + 8#64 + 8#64 = auxv + (offset + 16#64) := by bv_arith
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, pointsToWords64_cons,
      List.map_cons, tierCMetaAuxvTags, tierCMetaAuxvValues]
    rw [ha, ih]
    ac_rfl

/-- Arbitrary original auxv word pairs are scanned through the actual
backedge, with all interleaved tags and values preserved exactly. -/
theorem tierCAllocatorVm_meta_auxv_skip_pairs [RlpTierCHeapPlaced]
    (entries : List (BitVec 64 × BitVec 64))
    (htags : ∀ e ∈ entries, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (s0 : State) (auxv offset : BitVec 64)
    (hpc : s0.pc = tierCMetaInitPl25.base + 172#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = auxv) (hx19 : s0.readReg64 .x19 = offset) :
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 172#64) s0
      ((auxv + offset) ↦₆₄* (entries.flatMap fun e => [e.1, e.2]))
      (sepPost (fun sf => sf.readReg64 .x0 = auxv ∧
        sf.readReg64 .x19 = offset + BitVec.ofNat 64 (16 * entries.length) ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x19 (offset + BitVec.ofNat 64 (16 * entries.length))) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        ((auxv + offset) ↦₆₄* (entries.flatMap fun e => [e.1, e.2]))) := by
  have ht : ∀ tag ∈ entries.map Prod.fst, tag ≠ 0#64 ∧ tag ≠ 25#64 := by
    intro tag hm
    obtain ⟨entry, he, htag⟩ := List.mem_map.mp hm
    subst tag
    exact htags entry he
  have hloop := tierCAllocatorVm_meta_auxv_skips (entries.map Prod.fst) ht s0 auxv offset
    hpc hrun hx0 hx19
  have hframe := SepWP.frame_sepPost hloop
    (F := tierCMetaAuxvValues auxv offset (entries.map Prod.snd))
  simp only [List.length_map] at hframe
  apply SepWP.weaken_pre (Entails.of_eq (tierCAllocatorVm_meta_auxv_words auxv offset entries))
  refine SepWP.mono hframe ?_
  intro sf Q hpcf hrunf hf
  exact ⟨hf.1, Entails.trans hf.2
    (Entails.of_eq (tierCAllocatorVm_meta_auxv_words auxv offset entries).symm)⟩

end CaseStudies.AlloyRlp.Proofs
