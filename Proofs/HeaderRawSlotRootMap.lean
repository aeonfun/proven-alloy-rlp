module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootRequest

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Exact original-entry mapping history for a pending root group. The
mapping is still separate from the old heap until full-core absorption. -/
def RawSlotRootMapping (entry sf : State) (mb : BitVec 64) (len : Nat) : Prop :=
  mb ≠ 0#64 ∧ mb ≠ BitVec.allOnes 64 ∧ 4096 ∣ mb.toNat ∧ mb.toNat + len ≤ 2^48 ∧
  sf.brk = entry.brk ∧ MallocngProcPreserved entry sf ∧
  sf.mem.perm = (entry.mem.mapZero mb len).perm ∧
  sf.physMemAvail = entry.physMemAvail - len ∧ len ≤ entry.physMemAvail ∧
  entry.mem.canMap mb len = true ∧ MallocngMappedDelta 1 len entry.mem sf.mem ∧
  HeapRwUpgrade entry.mem sf.mem [] ∧
  (∀ ivs, MallocngNoOrphanMappings ivs (ivs ++ [(mb, len)]) entry.mem sf.mem)

def RawSlotRootMapOom (entry sf : State) (len : Nat) : Prop :=
  physPlusRw sf = physPlusRw entry ∧ sf.mem.perm = entry.mem.perm ∧
  sf.physMemAvail = entry.physMemAvail ∧ MallocngNoGapOrPhys sf len

/-- Actual root mmap argument preparation and BL, standard-SVC mmap, real
maplen/counter stores, and return to the group-publication cut. All old bytes,
new user mapping, full mapping token, stack224 and errno remain owned. -/
theorem raw_slot_root_map [RlpRawPlaced] (s0 : State) (sc cnt len : Nat)
    (m tp : BitVec 64) (counter errnoVal : BitVec 32) (F : SepProp)
    (hsc : sc < 48) (hOk : RootMmapParamsOk sc cnt len)
    (hpc : s0.pc = rawPl26.base + allocSlotOff_mmap_go) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hx19 : s0.readReg64 .x19 = m) (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx22 : s0.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 len)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_pub_add) s0
      (stackFrame s0 224 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
       ((rawAllocatorAddrs rawMpl).ctx + 12#64) ↦₃₂ counter ∗
       (m + 32#64) ↦₆₄ 0#64 ∗ F)
      (fun sf Q => ∃ mb,
        RawSlotRootMapping s0 sf mb len ∧ sf.sp = s0.sp ∧ sf.spAligned = true ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ physPlusRw sf = physPlusRw s0 ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        sf.readReg64 .x0 = mb ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 (min (4080 / slotStride sc - 1) (cnt - 1)) ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 (cnt - 1) ∧
        sf.readReg64 .x19 = m ∧ sf.readReg64 .x20 = BitVec.ofNat 64 cnt ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧
        sf.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x28 = BitVec.ofNat 64 cnt ∧
        Q = (stackFrame s0 224 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          ((rawAllocatorAddrs rawMpl).ctx + 12#64) ↦₃₂ (counter + 1#32) ∗
          (m + 32#64) ↦₆₄ (BitVec.ofNat 64 (len / 4096) <<< 12) ∗
          (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗ F))
      (fun sf => ⌜RawSlotRootMapOom s0 sf len⌝) := by
  obtain ⟨hcntLo, hcntHi, hlenLo, hlenDvd, hlenHi, _⟩ := hOk
  have hAlign : pageAlignUp len = len := by
    obtain ⟨k, rfl⟩ := hlenDvd
    unfold pageAlignUp PAGE_SIZE; omega
  let P := stackFrame s0 224 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
    ((rawAllocatorAddrs rawMpl).ctx + 12#64) ↦₃₂ counter ∗ (m + 32#64) ↦₆₄ 0#64 ∗ F
  have hprep := raw_slot_mmap_call_prep s0 len P hpc hrun hx26
  refine raw_slot_seq_loaded hcl (SepWP.mono hprep (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawSlotRootMapOom s0 sf len⌝) (by intro sf R _ hm; simp at hm)) ?_
  rintro sm Qm hpcm hrunm ⟨_, hspm, halm, hpres, h0m, h1m, h2m, h3m, h4m, h5m, hlrm, hrm, rfl⟩ hclm
  have h19m := (hrm .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19
  have h20m := (hrm .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20
  have h22m := (hrm .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx22
  have h24m := (hrm .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx24
  have h26m := (hrm .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26
  have h21m := hrm .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23m := hrm .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcall := raw_slot_mmap_call sm tp errnoVal len (by omega) (by omega) hpcm hrunm
    (halm.trans hsp) (hpres.1.1.2.2.1.trans htp) h0m
    (by rw [h1m, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) h2m h3m h4m h5m hclm
  rw [hlrm] at hcall
  have hpot : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hpres.2.1, rwBytes_congr (fun a => congrFun hpres.2.2 a)]
  have hcall' := SepWP.mono hcall (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawSlotRootMapOom s0 sf len⌝) (by
      intro sf R _ hm
      simp only [rawAllocatorMmapRwSpec, sepConj_assoc, satisfies_pure_sepConj] at hm
      rw [satisfies_pure_sepConj]
      exact ⟨⟨hm.1.trans hpot, hm.2.1.2.2.2.1.trans hpres.2.2,
        hm.2.1.2.2.2.2.1.trans hpres.2.1, by simpa only [hAlign] using hm.2.1.2.2.2.2.2.2⟩, hm.2.2⟩)
  have hstk : stackFrame s0 224 = memRegion (s0.sp - 224#64) 160 ∗ stackFrame sm 64 := by
    simp only [stackFrame, hspm]
    have he : s0.sp - 64#64 = s0.sp - 224#64 + BitVec.ofNat 64 160 := by bv_arith
    rw [he]
    exact memRegion_split' (n := 160) (k := 64) rfl rfl (by decide)
  dsimp only [P]
  rw [hstk]
  refine SepWP.weaken_pre (by sep_entail) (heapVecU8_seq_frame hcall'
    (F := memRegion (s0.sp - 224#64) 160 ∗
      ((rawAllocatorAddrs rawMpl).ctx + 12#64) ↦₃₂ counter ∗ (m + 32#64) ↦₆₄ 0#64 ∗ F) ?_)
  rintro sf Q hpcf hrunf ⟨hspf, hcs, hpotf, hclf, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [rawAllocatorMmapRwSpec, sepExists_sepConj_left, hAlign]
  apply SepWP.exists_elim
  intro mb
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hproc, hbrk, h0f, hne, hneg1, hal, hfit, hdelta, hperm, hphys, hbudget, hcan⟩
  have hperm0 : sf.mem.perm = (s0.mem.mapZero mb len).perm := by
    rw [hperm]; funext a; simp only [Memory.perm_mapZero, hpres.2.2]
  have hproc0 := MallocngProcPreserved.trans hpres.1.1 hproc
  have hdelta0 : MallocngMappedDelta 1 len s0.mem sf.mem := by
    simpa using MallocngMappedDelta.trans (VerifiedLibraries.Mallocng.Proofs.mappedDelta_of_perm_eq hpres.2.2) hdelta
  have hphys0 : sf.physMemAvail = s0.physMemAvail - len := by rwa [hpres.2.1] at hphys
  have hbudget0 : len ≤ s0.physMemAvail := by rwa [hpres.2.1] at hbudget
  have hcan0 : s0.mem.canMap mb len = true := by rwa [Memory.canMap_congr hpres.2.2] at hcan
  have hbrk0 : sf.brk = s0.brk := hbrk.trans hpres.1.2.1
  have hsp0 : sf.sp = s0.sp := hspf.trans hspm
  have hal0 : sf.spAligned = true := by simpa only [State.spAligned, hsp0] using hsp
  have hmp : (len / 4096) * 4096 = len := Nat.div_mul_cancel hlenDvd
  let Frame := (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗
    stackFrame sm 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ memRegion (s0.sp - 224#64) 160 ∗ F
  refine SepWP.weaken_pre (P' := ((rawAllocatorAddrs rawMpl).ctx + 12#64) ↦₃₂ counter ∗
      (m + 32#64) ↦₆₄ 0#64 ∗ Frame) (by dsimp only [Frame]; sep_entail) ?_
  have ha := raw_slot_root_after_mmap sf m mb counter sc cnt (len / 4096) Frame hsc hcntLo hcntHi
    (by omega) (by omega) hneg1 hpcf hrunf h0f (hcs.1.trans h19m) (hcs.2.1.trans h20m)
    (hcs.2.2.2.1.trans h22m) (hcs.2.2.2.2.2.1.trans h24m)
    (by rw [hmp]; exact hcs.2.2.2.2.2.2.2.1.trans h26m) hclf
  refine SepWP.mono_frozen (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hclf
    (SepWP.mono ha (fun _ _ _ _ h => h)
      (oom' := fun so => ⌜RawSlotRootMapOom s0 so len⌝) (by intro so R _ hm; simp at hm)) ?_
  rintro so Qo _ _ hclo ⟨_, hspo, halo, hpreso, h0o, h1o, h2o, h28o, hro, hQo⟩
  have hp0 : so.mem.perm = (s0.mem.mapZero mb len).perm := hpreso.2.2.trans hperm0
  have hpost : RawSlotRootMapping s0 so mb len := ⟨hne, hneg1, hal, hfit,
    hpreso.1.2.1.trans hbrk0, MallocngProcPreserved.trans hproc0 hpreso.1.1, hp0,
    hpreso.2.1.trans hphys0, hbudget0, hcan0,
    mappedDelta_perm_right hdelta0 hpreso.2.2,
    rawAllocator_mmapRw_upgrade hp0 [], raw_malloc_mmap_no_orphan hp0⟩
  refine ⟨mb, hpost, hspo.trans hsp0, halo.trans hal0,
    hpreso.1.2.2.trans (hcs.2.2.2.2.2.2.2.2.2.2.2.trans hpres.1.2.2),
    ?_, ?_, h0o, h1o, h2o,
    (hro .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hcs.1.trans h19m),
    (hro .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hcs.2.1.trans h20m),
    (hro .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hcs.2.2.1.trans h21m),
    (hro .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hcs.2.2.2.1.trans h22m),
    (hro .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hcs.2.2.2.2.1.trans h23m),
    by simpa only [Nat.sub_add_cancel hcntLo] using h28o, ?_⟩
  · have hp : physPlusRw so = physPlusRw sf := by simp only [physPlusRw, hpreso.2.1, rwBytes_congr (fun a => congrFun hpreso.2.2 a)]
    exact hp.trans (hpotf.trans hpot)
  · exact hclo
  · rw [hQo]
    dsimp only [Frame]
    ac_rfl

end CaseStudies.AlloyRlp.Proofs.Raw
