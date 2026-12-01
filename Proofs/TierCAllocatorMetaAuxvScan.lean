module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaAuxv
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaCopyOwned

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original interleaved auxv cells, retaining both tag and value words. -/
def tierCMetaAuxvPairs (auxv offset : BitVec 64) : List (BitVec 64 × BitVec 64) → SepProp
  | [] => emp
  | (tag, value) :: rest => ((auxv + offset) ↦₆₄ tag) ∗ ((auxv + offset + 8#64) ↦₆₄ value) ∗
      tierCMetaAuxvPairs auxv (offset + 16#64) rest

theorem tierCMetaAuxvPairs_words (auxv offset : BitVec 64)
    (entries : List (BitVec 64 × BitVec 64)) :
    tierCMetaAuxvPairs auxv offset entries =
      ((auxv + offset) ↦₆₄* (entries.flatMap fun e => [e.1, e.2])) := by
  induction entries generalizing offset with
  | nil => simp [tierCMetaAuxvPairs, pointsToWords64_nil]
  | cons e es ih =>
    simp only [tierCMetaAuxvPairs, List.flatMap_cons, List.cons_append, List.nil_append,
      pointsToWords64_cons, ih]
    rw [show auxv + offset + 8#64 + 8#64 = auxv + (offset + 16#64) by bv_arith]

theorem tierCMetaAuxvPairs_append (auxv offset : BitVec 64)
    (xs ys : List (BitVec 64 × BitVec 64)) :
    tierCMetaAuxvPairs auxv offset (xs ++ ys) =
      tierCMetaAuxvPairs auxv offset xs ∗
        tierCMetaAuxvPairs auxv (offset + BitVec.ofNat 64 (16 * xs.length)) ys := by
  induction xs generalizing offset with
  | nil => simp [tierCMetaAuxvPairs]
  | cons x xs ih =>
    simp only [List.cons_append, tierCMetaAuxvPairs, ih, List.length_cons,
      Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
    rw [show (offset + 16#64) + BitVec.ofNat 64 (16 * xs.length) =
      offset + (BitVec.ofNat 64 (16 * xs.length) + 16#64) by bv_arith]
    simp only [sepConj_assoc]

/-- All skip iterations in the paired-cell form used by the actual core. -/
theorem tierCAllocatorVm_meta_auxv_skip_cells [RlpTierCHeapPlaced]
    (entries : List (BitVec 64 × BitVec 64))
    (htags : ∀ e ∈ entries, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (s0 : State) (auxv offset : BitVec 64)
    (hpc : s0.pc = tierCMetaInitPl25.base + 172#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = auxv) (hx19 : s0.readReg64 .x19 = offset) :
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 172#64) s0 (tierCMetaAuxvPairs auxv offset entries)
      (sepPost (fun sf => sf.readReg64 .x0 = auxv ∧
        sf.readReg64 .x19 = offset + BitVec.ofNat 64 (16 * entries.length) ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x19 (offset + BitVec.ofNat 64 (16 * entries.length))) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (tierCMetaAuxvPairs auxv offset entries)) := by
  simp only [tierCMetaAuxvPairs_words]
  exact tierCAllocatorVm_meta_auxv_skip_pairs entries htags s0 auxv offset hpc hrun hx0 hx19

/-- The real AT_RANDOM dispatch also retains the auxv base in X0. -/
theorem tierCAllocatorVm_meta_auxv_random_base [RlpTierCHeapPlaced] (s0 : State)
    (auxv offset : BitVec 64)
    (hpc : s0.pc = tierCMetaInitPl25.base + 172#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = auxv) (hx19 : s0.readReg64 .x19 = offset) :
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 140#64) s0 ((auxv + offset) ↦₆₄ 25#64)
      (sepPost (fun sf => sf.readReg64 .x0 = auxv ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        ((auxv + offset) ↦₆₄ 25#64)) := by
  simp only [Reg.x0, Reg.x19] at hx0 hx19
  iterate 5 wp_step
  wp_done

theorem tierCAllocatorMetaCs19_overwrite {s0 sf : State} {old : BitVec 64}
    (hc : CalleeSavedPreserved (s0.writeReg64 .x19 old) sf) (next : BitVec 64) :
    CalleeSavedPreserved (s0.writeReg64 .x19 next) (sf.writeReg64 .x19 next) := by
  simp only [CalleeSavedPreserved, arm64_norm] at hc ⊢
  exact hc.2

/-- The complete real auxv loop on any concrete snapshot: arbitrary prefix,
AT_RANDOM dispatch, owned eight-byte stock memcpy, caller backedge and
arbitrary suffix. All original table/source/libc cells survive and the exact
secret reaches scratch. No auxv length or no-wrap premise is needed here. -/
theorem tierCAllocatorVm_meta_auxv_scan [RlpTierCHeapPlaced]
    (s0 : State) (auxv offset random dest secret : BitVec 64)
    (pre suf : List (BitVec 64 × BitVec 64))
    (hpre : ∀ e ∈ pre, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hsuf : ∀ e ∈ suf, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hpc : s0.pc = tierCMetaInitPl25.base + 172#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = auxv) (hx19 : s0.readReg64 .x19 = offset)
    (hx21 : s0.readReg64 .x21 = dest) (hx22 : s0.readReg64 .x22 = nestedMpl.ρ "__libc") :
    let entries := pre ++ [(25#64, random)] ++ suf
    let finish := offset + BitVec.ofNat 64 (16 * (pre.length + 1 + suf.length))
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 172#64) s0
      (tierCMetaAuxvPairs auxv offset entries ∗ memRegion dest 8 ∗
        ((random + 8#64) ↦₆₄ secret) ∗ ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv))
      (sepPost (fun sf => sf.readReg64 .x0 = auxv ∧ sf.readReg64 .x19 = finish ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved (s0.writeReg64 .x19 finish) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (tierCMetaAuxvPairs auxv offset entries ∗ (dest ↦₆₄ secret) ∗
          ((random + 8#64) ↦₆₄ secret) ∗ ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv))) := by
  dsimp only
  let rp := offset + BitVec.ofNat 64 (16 * pre.length)
  let sp := rp + 16#64
  let finish := offset + BitVec.ofNat 64 (16 * (pre.length + 1 + suf.length))
  have hfinish : sp + BitVec.ofNat 64 (16 * suf.length) = finish := by
    dsimp only [sp, rp, finish]
    simp only [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
    bv_arith
  have hpack : tierCMetaAuxvPairs auxv offset (pre ++ [(25#64, random)] ++ suf) =
      tierCMetaAuxvPairs auxv offset pre ∗ ((auxv + rp) ↦₆₄ 25#64) ∗
      ((auxv + rp + 8#64) ↦₆₄ random) ∗ tierCMetaAuxvPairs auxv sp suf := by
    rw [List.append_assoc, tierCMetaAuxvPairs_append]
    simp only [tierCMetaAuxvPairs, List.singleton_append, rp, sp]
  rw [hpack]
  refine SepWP.bind_sepPost
    (tierCAllocatorVm_meta_auxv_skip_cells pre hpre s0 auxv offset hpc hrun hx0 hx19)
    (F := ((auxv + rp) ↦₆₄ 25#64) ∗ ((auxv + rp + 8#64) ↦₆₄ random) ∗
      tierCMetaAuxvPairs auxv sp suf ∗ memRegion dest 8 ∗
      ((random + 8#64) ↦₆₄ secret) ∗ ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv))
    (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h0m, h19m, hspm, hcsm, hprocm, hmemm, hphysm, hbrkm⟩
  have hcall := tierCAllocatorVm_meta_auxv_random_base sm auxv rp hpcm hrunm h0m h19m
  refine SepWP.bind_sepPost hcall
    (F := tierCMetaAuxvPairs auxv offset pre ∗ ((auxv + rp + 8#64) ↦₆₄ random) ∗
      tierCMetaAuxvPairs auxv sp suf ∗ memRegion dest 8 ∗
      ((random + 8#64) ↦₆₄ secret) ∗ ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv))
    (by sep_entail) ?_
  intro sc hpcc hrunc hc
  rcases hc with ⟨h0c, hspc, hcsc, hprocc, hmemc, hphysc, hbrkc⟩
  have hcsP := CalleeSavedPreserved.trans hcsm hcsc
  have h19c : sc.readReg64 .x19 = rp := hcsc.readReg64_x19.trans h19m
  have h21c : sc.readReg64 .x21 = dest := hcsP.readReg64_x21.trans hx21
  have h22c : sc.readReg64 .x22 = nestedMpl.ρ "__libc" := hcsP.readReg64_x22.trans hx22
  have hcopy := tierCAllocatorVm_meta_auxv_copy_owned sc auxv rp random dest (unpack64 secret)
    (by simp) hpcc hrunc (by simpa only [State.spAligned, hspc, hspm] using hsp)
    (by rwa [hmemc, hmemm]) h0c h19c h21c h22c
  simp only [← pointsTo64_eq_pointsToBytes] at hcopy
  refine SepWP.bind_sepPost hcopy
    (F := tierCMetaAuxvPairs auxv offset pre ∗ ((auxv + rp) ↦₆₄ 25#64) ∗
      tierCMetaAuxvPairs auxv sp suf) (by sep_entail) ?_
  intro sd hpcd hrund hd
  rcases hd with ⟨h0d, h19d, hspd, hcsd, hprocd, hpermd, hphysd, hbrkd⟩
  have hcsPD := CalleeSavedPreserved.trans (tierCAllocatorMetaCs19_overwrite hcsP sp) hcsd
  have htail := tierCAllocatorVm_meta_auxv_skip_cells suf hsuf sd auxv sp hpcd hrund h0d h19d
  refine SepWP.done_sepPost htail
    (F := tierCMetaAuxvPairs auxv offset pre ∗ ((auxv + rp) ↦₆₄ 25#64) ∗
      ((auxv + rp + 8#64) ↦₆₄ random) ∗ (dest ↦₆₄ secret) ∗
      ((random + 8#64) ↦₆₄ secret) ∗ ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv))
    (by sep_entail) ?_ (by sep_entail)
  intro sf hpcf hrunf hf
  rcases hf with ⟨h0f, h19f, hspf, hcsf, hprocf, hmemf, hphysf, hbrkf⟩
  have hcsAll := CalleeSavedPreserved.trans
    (tierCAllocatorMetaCs19_overwrite hcsPD (sp + BitVec.ofNat 64 (16 * suf.length))) hcsf
  rw [hfinish] at hcsAll
  have hprocAll : MallocngProcPreserved s0 sf := by
    rcases hprocm with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    rcases hprocc with ⟨b1, b2, b3, b4, b5, b6, b7⟩
    rcases hprocd with ⟨c1, c2, c3, c4, c5, c6, c7⟩
    rcases hprocf with ⟨d1, d2, d3, d4, d5, d6, d7⟩
    exact ⟨d1.trans (c1.trans (b1.trans a1)), d2.trans (c2.trans (b2.trans a2)),
      d3.trans (c3.trans (b3.trans a3)), d4.trans (c4.trans (b4.trans a4)),
      d5.trans (c5.trans (b5.trans a5)), d6.trans (c6.trans (b6.trans a6)),
      d7.trans (c7.trans (b7.trans a7))⟩
  exact ⟨h0f, h19f.trans hfinish, hspf.trans (hspd.trans (hspc.trans hspm)), hcsAll,
    hprocAll,
    (congrArg Memory.perm hmemf).trans
      (hpermd.trans (congrArg Memory.perm (hmemc.trans hmemm))),
    hphysf.trans (hphysd.trans (hphysc.trans hphysm)),
    hbrkf.trans (hbrkd.trans (hbrkc.trans hbrkm))⟩

end CaseStudies.AlloyRlp.Proofs
