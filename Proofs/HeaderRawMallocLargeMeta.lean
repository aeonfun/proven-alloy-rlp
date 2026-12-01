module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocMeta

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A terminal shortage along the actual large malloc prefix. The size
witness identifies an actual failed request, not a presumed allocator policy. -/
def RawMallocLargeOom (s0 sf : State) (req : BitVec 64) (peakCount : Nat) : Prop :=
  physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
    ∃ sz : Nat, sz ≤ pageAlignUp (req.toNat + 20) + allocMetaPlacedByteBound peakCount ∧
      MallocngNoGapOrPhys sf sz ∧ s0.physMemAvail ≤ sf.physMemAvail + pageAlignUp (req.toNat + 20)

/-- Every spatial resource after large malloc's actual metadata return.
The user mapping is still pending group construction, and the complete
704-byte frame is split into metadata's224, untouched400 and actual80 saves. -/
def rawMallocLargeMetaStorage [RlpRawPlaced] (s0 sf : State) (st : MallocngSt)
    (inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp req : BitVec 64) : SepProp :=
  ∃∗ sm : State, ∃∗ mb : BitVec 64,
    ⌜RawMallocLargeMmapStable s0 sm req ∧ RawMallocLargeMapping s0 sm req mb ∧
      sf.readReg64 .x19 = mb ∧
      s0.physMemAvail ≤ sf.physMemAvail + pageAlignUp (req.toNat + 20) +
        4096 + allocMetaPlacedByteBound peakCount⌝ ∗
    rawMallocMetaStorage sm sf st inflight liveCost peakCost peakCount γ tp mb req.toNat ∗
    (mb ↦ₛ List.replicate (pageAlignUp (req.toNat + 20)) 0#8) ∗
    memMapped mb (pageAlignUp (req.toNat + 20)) ∗
    memRegion (s0.sp - 704#64) 400 ∗ rawMallocSavedRegs (s0.sp - 80#64) s0 ∗
    memRegion (s0.sp - 8#64) 8

/-- Actual original malloc entry, initial mmap/SVC/return, both sequence
branches, metadata BL, all metadata paths and RET to malloc+580. This
retains the original heap/core, pending zeroed mapping, every caller stack
byte and exact normal/terminal physical accounting. -/
theorem raw_malloc_large_to_meta [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp req : BitVec 64)
    (hInflight : inflight ≤ 7) (hCount : totalLiveCount st ≤ peakCount)
    (hlarge : 131051 < req.toNat) (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (hx0 : s0.readReg64 .x0 = req)
    (hpc : s0.pc = rawPl27.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 580#64) s0
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704)
      (sepPostState (fun sf => sf.sp = s0.sp - 80#64 ∧
        sf.readReg64 .fp = s0.sp - 80#64 ∧ sf.readReg64 .x20 = req ∧
        sf.readReg64 .x21 = req + 20#64 ∧ MallocImplUntouchedCS s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => rawMallocLargeMetaStorage s0 sf st inflight liveCost peakCost peakCount γ tp req))
      (fun sf => ⌜RawMallocLargeOom s0 sf req peakCount⌝) := by
  unfold MallocngRuntime
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro errnoVal
  have hc := raw_malloc_large_mmap s0 req tp errnoVal hlarge hmax hx0 hpc hrun hsp htp hcl
  have hc' := SepWP.mono hc (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawMallocLargeOom s0 sf req peakCount⌝) (by
      intro sf R _ hm
      rw [satisfies_pure_sepConj] at hm ⊢
      rcases hm.1 with ⟨hpot, hp, hphys, hshort⟩
      exact ⟨⟨hpot, heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hp a),
        pageAlignUp (req.toNat + 20), Nat.le_add_right _ _, hshort, by rw [hphys]; omega⟩, hm.2⟩)
  refine SepWP.weaken_pre (by sep_entail) (heapVecU8_seq_frame hc'
    (F := MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
      (((rawAllocatorAddrs rawMpl).libc + 3#64) ↦₈ 0#8) ∗
      (((rawAllocatorAddrs rawMpl).libc + 48#64) ↦₆₄ 4096#64)) ?_)
  intro sm Q hpcm hrunm ⟨hstable, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  unfold rawMallocLargeMmapStorage
  simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim
  intro mb
  apply SepWP.pure_elim
  intro hmapping
  have hmap := hmapping
  rcases hmapping with ⟨hx0m, hne, hn1, halign, hfit, hbrkm, hprocm,
    hd, hfresh, hpmap, hphysm, hbudget, hupm, hnom⟩
  rcases hstable with ⟨hspm, hfpm, h20m, h21m, h26m, h27m, h28m, hvm, hpotm, hclm⟩
  have hspA : sm.spAligned = true := by
    simpa only [State.spAligned, hspm] using spAligned_sub s0.sp 80#64 hsp
  have hm := raw_malloc_large_meta_call sm st inflight liveCost peakCost peakCount γ tp mb req.toNat
    hInflight hCount hn1 hpcm hrunm hspA (hprocm.2.2.1.trans htp) hx0m
    (by simpa using h20m) hclm
  have hm' := SepWP.mono hm (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawMallocLargeOom s0 sf req peakCount⌝) (by
      intro sf R _ hh
      rw [satisfies_pure_sepConj] at hh ⊢
      rcases hh.1 with ⟨hpot, hup, ⟨sz, hsz, hshort⟩, hphys⟩
      refine ⟨⟨hpot.trans hpotm, ?_, sz, by omega, hshort.symm, by rw [hphys, hphysm]; omega⟩, hh.2⟩
      intro a ha hr
      have he : sm.mem.perm a = s0.mem.perm a := by
        rw [hpmap, Memory.perm_mapZero]
        simp only [ha, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
      simpa only [he] using hup a (by rwa [he]) hr)
  have hs : memRegion (s0.sp - 704#64) 624 =
      memRegion (s0.sp - 704#64) 400 ∗ stackFrame sm 224 := by
    rw [stackFrame, hspm]
    have he : s0.sp - 80#64 - 224#64 = s0.sp - 704#64 + BitVec.ofNat 64 400 := by bv_arith
    rw [he]
    exact memRegion_split' (n := 400) (k := 224) rfl rfl (by decide)
  rw [hs]
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hm'
    (F := (mb ↦ₛ List.replicate (pageAlignUp (req.toNat + 20)) 0#8) ∗
      memMapped mb (pageAlignUp (req.toNat + 20)) ∗ memRegion (s0.sp - 704#64) 400 ∗
      rawMallocSavedRegs (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 8#64) 8) ?_)
  · have hb := hprocm.2.2.2.1
    simp only [MallocngRuntime, hb, hbrkm]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply Entails.sepExists_right errnoVal
    sep_entail
  intro sf Qf hpcf hrunf ⟨hpF, hQf⟩
  rcases hpF with ⟨hspF, h19F, h20F, h21F, _, _, _, _, hfpF, hcsF, hprocF, hpotF, hclF⟩
  refine SepWP.weaken_pre (sepConj_mono_left hQf) ?_
  unfold rawMallocMetaStorage
  simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim
  intro sc
  apply SepWP.pure_elim
  intro hmeta
  have hmetacopy := hmeta
  rcases hmeta with ⟨hprefix, hret, hrw, hphys⟩
  apply SepWP.done hpcf hrunf
  refine ⟨⟨hspF.trans hspm, hfpF.trans hfpm, by simpa using h20F,
    h21F.trans h21m, ⟨hcsF.1.trans h26m, hcsF.2.1.trans h27m,
      hcsF.2.2.1.trans h28m, hcsF.2.2.2.trans hvm⟩,
    procPres_trans hprocm hprocF, by rwa [hpotm] at hpotF, hclF⟩, ?_⟩
  unfold rawMallocLargeMetaStorage
  apply Entails.sepExists_right sm
  apply Entails.sepExists_right mb
  apply Entails.pure_right
    ⟨⟨hspm, hfpm, h20m, h21m, h26m, h27m, h28m, hvm, hpotm, hclm⟩, hmap, h19F, by omega⟩
  unfold rawMallocMetaStorage
  apply Entails.trans (Entails.pure_right hmetacopy (Entails.refl _))
  simp only [← sepConj_assoc, sepExists_sepConj_left]
  apply Entails.sepExists_right sc
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
