module

public import CaseStudies.AlloyRlp.Proofs.HeapEncodeU64Code
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorCall
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8SuccessPost
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorFinish
public import CaseStudies.AlloyRlp.Proofs.HeapOomSnapshot

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem heapE64Stable_alloc {entry sm sa : State} (hm : heapE64Stable entry sm)
    (hc : CalleeSavedPreserved sm sa) (hp : MallocngProcPreserved sm sa) :
    heapE64Stable entry sa := by
  unfold heapE64Stable CalleeSavedPreserved MallocngProcPreserved at *
  simp_all

/-- All u64 values, using the exact reviewed heap contract. The only call
assumption is the allocator bundle at the real interface. -/
theorem heapEncodeU64_placed [RlpHeapPlaced] (ctx : HeapContext)
    (hAlloc : AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface heapMpl)
    (value : BitVec 64) (initial : List UInt8) :
    let h : HeapContext := { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface }
    let prog := heapPC14.rebase heapPl14.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_u64_vec")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (fun m => [(.x0, value), (.x1, m.output)])
          [] initial 1 (encodeU64VecResult value.toNat))) := by
  dsimp only
  let h : HeapContext := { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface }
  change subroutine_ok _ _ (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
    (heapCallSpec heapMpl h (fun m => [(.x0, value), (.x1, m.output)])
      [] initial 1 (encodeU64VecResult value.toNat)))
  wp_entry
  have hargs : ∀ rv ∈ [(.x0, value), (.x1, a.output)], s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, value) (by simp)
  have hx1 := hargs (.x1, a.output) (by simp)
  have hsp0 : s0.sp = a.sp := by assumption
  have hlen : initial.length = 40 := by assumption
  have hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem := by assumption
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 40 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  have hbounds := heapE64_length_bounds value
  have hreq : u64Length value.toNat ≤ heapMaxRequest 0 := by
    dsimp only [heapMaxRequest]; omega
  have hreqMax : u64Length value.toNat ≤ MallocngMaxAllocSize := by
    dsimp only [MallocngMaxAllocSize]; omega
  have hnat : (BitVec.ofNat 64 (u64Length value.toNat)).toNat = u64Length value.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have henter := heapEncodeU64_pure_enter s0 value a.output
    (by wp_norm_lhs) (by assumption) (by assumption) hx0 hx1 hcl
  have henterLift := heapVecU8_with_steps (SepWP.lift_noSyscalls
    (prog := heapPC14.rebase heapPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) henter)
  have henter' : SepWP (heapPC14.rebase heapPl14.base (fun _ => none)) (heapMpl.base 44) s0
      (memRegion (s0.sp - 80#64) 80)
      (sepPost (fun sm => Steps (heapPC14.rebase heapPl14.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧ sm.sp = s0.sp - 80#64 ∧
        sm.readReg64 .lr = heapPl14.base + 68#64 ∧
        sm.readReg64 .x0 = BitVec.ofNat 64 (u64Length value.toNat) ∧
        sm.readReg64 .x19 = a.output ∧
        sm.readReg64 .x20 = BitVec.ofNat 64 (u64Length value.toNat) ∧
        sm.readReg64 .x22 = value ∧
        sm.readReg64 .x23 = 9#64 - (value.clz >>> 3) ∧
        sm.readReg64 .x24 = value.clz >>> 3 ∧ heapE64Stable s0 sm)
        (memRegion (s0.sp - 80#64) 16 ∗ heapE64Saved (s0.sp - 80#64) s0))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h 0 s0 sf⌝) :=
    SepWP.mono henterLift (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  simp only [inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  apply MultiPlacedLib.seq_codeLoaded (mid := heapMpl.base 44) hcl
  refine SepWP.bind_sepPost henter'
    (F := memRegion a.output 40 ∗ memRegion (s0.sp - 8192#64) 8112 ∗
      heapLibraryData heapMpl ∗
      MallocngEnv h.iface h.γ (heapMallocngAddrs heapMpl) h.tp h.brkStart
        h.budget h.dynamicIvs s0) ?_ ?_
  · rw [← hsp0]
    dsimp only [heapScratchBytes]
    rw [memRegion_split_sub s0.sp 8192 8112 80]
    apply Entails.trans (sepConj_mono_left hmem)
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hsteps, hvm, hspm, hlrm, h0m, h19m, h20m, h22m, h23m, h24m, hstablem⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2
    have hspal : sm.spAligned = true := by
      unfold State.spAligned at *
      rw [hspm]
      bv_arith
    have hscratch : memRegion (s0.sp - 8192#64) 8112 =
        memRegion (s0.sp - 8192#64) 7088 ∗ stackFrameAt sm.sp mallocngStackBytes := by
      rw [show (8112 : Nat) = 7088 + 1024 by decide,
        memRegion_split _ 7088 1024 (by decide), stackFrameAt_eq_memRegion sm.sp mallocngStackBytes (by decide)]
      congr 2
      rw [hspm]
      dsimp only [mallocngStackBytes]
      bv_arith
    have hcall := heapVecU8_malloc_cross hAlloc h.γ
      (heapPC14.rebase heapPl14.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    rw [← heapAllocatorMallocSpec_reviewed] at hcall
    apply MultiPlacedLib.seq_codeLoaded (mid := sm.readReg64 .lr) hclm
    refine SepWP.weaken_pre (P' :=
      (MallocngEnv h.iface h.γ (heapMallocngAddrs heapMpl) h.tp h.brkStart h.budget h.dynamicIvs sm ∗
        stackFrameAt sm.sp mallocngStackBytes) ∗
      (memRegion a.output 40 ∗ memRegion (s0.sp - 80#64) 16 ∗
        heapE64Saved (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 8192#64) 7088 ∗
        heapLibraryData heapMpl)) ?_ ?_
    · rw [hscratch, ← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart
        h.budget h.dynamicIvs s0 sm hprocm hvm.2.2.1]
      sep_entail
    · apply heap_sepWP_with_pre
      intro hEntryPre
      have hEntryEnv : sm.mem ⊨ MallocngEnv h.iface h.γ (heapEntryMallocngAddrs heapMpl)
          h.tp h.brkStart h.budget h.dynamicIvs sm := by
        change sm.mem ⊨ MallocngEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
          h.tp h.brkStart h.budget h.dynamicIvs sm
        rw [← heapAllocator_env_base_match]
        exact heap_satisfies_left (heap_satisfies_left hEntryPre)
      refine SepWP.call_subroutine_frame hcall
        (x := (BitVec.ofNat 64 (u64Length value.toNat), sm.sp, h.tp, h.brkStart,
          h.budget, h.dynamicIvs))
        (F := memRegion a.output 40 ∗ memRegion (s0.sp - 80#64) 16 ∗
          heapE64Saved (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 8192#64) 7088 ∗
          heapLibraryData heapMpl)
        hpcm hrunm hspal rfl ?_ ?_ ?_ ?_ ?_
      · intro R hm
        simpa [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec, hclm, h0m,
          SizeT, SemType.valWf, sepConj_assoc] using hm
      · intro R sf hs hm
        simp [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec] at hm
      · intro R code sf hs hm
        simp [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec] at hm
      · intro sa hpca hruna hspa hcsa
        simp only [MultiPlacedLib.withCodeLoaded]
        rw [heapVecU8_malloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa only [hnat] using hreqMax)]
        simp only [hnat, sepConj_assoc]
        apply SepWP.pure_elim
        rintro ⟨⟨hne, halign, hwrap⟩, haccount⟩
        apply SepWP.done hpca hruna
        intro hcla
        have hspaa : sa.spAligned = true := by simpa only [State.spAligned, hspa] using hspal
        have hstablea := heapE64Stable_alloc hstablem hcsa haccount.1
        have h19a : sa.readReg64 .x19 = a.output := hcsa.1.trans h19m
        have h20a : sa.readReg64 .x20 = BitVec.ofNat 64 (u64Length value.toNat) := hcsa.2.1.trans h20m
        have h22a : sa.readReg64 .x22 = value := hcsa.2.2.2.1.trans h22m
        have h23a : sa.readReg64 .x23 = 9#64 - (value.clz >>> 3) := hcsa.2.2.2.2.1.trans h23m
        have h24a : sa.readReg64 .x24 = value.clz >>> 3 := hcsa.2.2.2.2.2.1.trans h24m
        have ht := heapEncodeU64_pure_tail s0 sa value a.output (sa.readReg64 .x0) hne
          (hpca.trans hlrm) hruna hspaa rfl h19a h20a h22a h23a h24a hstablea hcla
        have htail := heapVecU8_with_steps (SepWP.lift_noSyscalls
      (prog := heapPC14.rebase heapPl14.base (fun _ => none))
          (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ht)
        have htail' : SepWP (heapPC14.rebase heapPl14.base (fun _ => none))
            (s0.readReg64 .lr) sa
            (memRegion (sa.readReg64 .x0) (u64Length value.toNat) ∗ memRegion a.output 40 ∗
              memRegion sa.sp 16 ∗ heapE64Saved sa.sp s0)
            (sepPost (fun sf => Steps (heapPC14.rebase heapPl14.base (fun _ => none)) sa sf ∧
              ProofLib.NonSyscallPreserved sa sf ∧ sf.readReg64 .x0 = 0#64 ∧
              sf.sp = sa.sp + 80#64 ∧ CalleeSavedPreserved s0 sf ∧
              sf.tpidrEl0 = sa.tpidrEl0 ∧ sf.sigActions = sa.sigActions)
              (pointsToBytes (sa.readReg64 .x0) ((encodeU64 value.toNat).map UInt8.toBitVec) ∗
                pointsToBytes a.output ((heapRecord (sa.readReg64 .x0).toNat (u64Length value.toNat)
                  (encodeU64VecResult value.toNat)).map UInt8.toBitVec) ∗ memRegion sa.sp 80)) :=
          SepWP.mono htail (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
        refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost htail'
          (F := h.iface.Block h.γ (sa.readReg64 .x0) (u64Length value.toNat) ∗
            MallocngPostEnv h.iface h.γ (heapMallocngAddrs heapMpl) h.tp h.brkStart
              (mallocngAllocBudget true (u64Length value.toNat) h.budget) h.dynamicIvs sm sa ∗
            stackFrameAt sm.sp mallocngStackBytes ∗ memRegion (s0.sp - 8192#64) 7088 ∗
            heapLibraryData heapMpl))) ?_ (by wp_close_oom_default)
        · rw [hspa, hspm]
          sep_entail
        · intro sf Q hpcf hrunf hf
          rcases hf with ⟨⟨hstepsf, hvmf, hret, hspf, hcsf, htpf, hsigf⟩, hQ⟩
          have hprocf : MallocngProcPreserved sa sf :=
            ⟨hvmf.2.2.2.2.2.2, hvmf.1, htpf, hvmf.2.2.2.1,
              hstepsf.oracle_eq_of_standard rfl
                (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _),
              hstepsf.symtab_eq, hsigf⟩
          have hproc : MallocngProcPreserved s0 sf := by
            rcases hprocm with ⟨a1, a2, a3, a4, a5, a6, a7⟩
            rcases haccount.1 with ⟨b1, b2, b3, b4, b5, b6, b7⟩
            rcases hprocf with ⟨c1, c2, c3, c4, c5, c6, c7⟩
            exact ⟨c1.trans (b1.trans a1), c2.trans (b2.trans a2),
              c3.trans (b3.trans a3), c4.trans (b4.trans a4),
              c5.trans (b5.trans a5), c6.trans (b6.trans a6), c7.trans (b7.trans a7)⟩
          refine ⟨?_, ?_, hcsf⟩
          · intro hm
            have henv := heapVecU8_postEnv_resume h.iface h.γ (heapMallocngAddrs heapMpl)
              h.tp h.brkStart (mallocngAllocBudget true (u64Length value.toNat) h.budget)
              h.dynamicIvs sm sa sf hprocf hvmf.2.2.1 hvmf.2.1
            have hpref := heapVecU8_postEnv_prefix h.iface h.γ (heapMallocngAddrs heapMpl)
              h.tp h.brkStart (mallocngAllocBudget true (u64Length value.toNat) h.budget)
              h.dynamicIvs s0 sm sf hvm.2.1
            rw [hpref] at henv
            have hbudget := heapBudgetPost_alloc h 0 (u64Length value.toNat) hbounds.1 hreq
            have hpost := heap_success_post h heapMpl a [] initial (encodeU64 value.toNat)
              (sa.readReg64 .x0) 1 (u64Length value.toNat) (u64Length value.toNat) 0
              (mallocngAllocBudget true (u64Length value.toNat) h.budget)
              (by simp only [Nat.one_mul, u64Length]) (by omega) hne (Nat.mod_one _) (by simpa using Nat.le_of_lt hwrap)
              Iff.rfl (by omega) (by simpa using hreq) (by simpa using hbudget) hret hproc
            simp only [heapCallSpec, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj] at hpost
            apply Satisfies.mono (sepConj_mono_left (Entails.trans hQ (Entails.trans ?_ hpost))) hm
            apply Entails.trans (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_left (Q := stackFrameAt sm.sp mallocngStackBytes ∗
                memRegion (s0.sp - 8192#64) 7088 ∗ heapLibraryData heapMpl) henv)))
            rw [heapSuccessFrame_flat]
            simp only [encodeU64VecResult, encodeU64Vec, heapByteResult]
            simp only [inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj, Nat.one_mul,
              show (encodeU64 value.toNat).length = u64Length value.toNat from rfl,
              Nat.sub_self, memRegion_zero, heapScratchBytes]
            rw [← hsp0, memRegion_split_sub s0.sp 8192 8112 80, hscratch, hspa, hspm]
            sep_entail
          · rw [hspa, hspm] at hspf
            simpa only [BitVec.sub_add_cancel] using hspf
      · intro R sf hs hm
        have ho : sf.mem ⊨ ⌜MallocngOomCond Syscall.standard
            (u64Length value.toNat) h.budget.peakCount sm sf⌝ ∗ R :=
          Satisfies.drop_mid (F := memRegion a.output 40 ∗ memRegion (s0.sp - 80#64) 16 ∗
            heapE64Saved (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 8192#64) 7088 ∗
            heapLibraryData heapMpl)
            (by simpa [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec, hnat,
              hreqMax, sepConj_assoc] using hm)
        simp only [satisfies_pure_sepConj] at ho ⊢
        exact ⟨heapAllocatorTerminalOom_malloc heapMpl h 0 s0 sm sf
          (BitVec.ofNat 64 (u64Length value.toNat)) h.budget
          (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
          hsteps hrunm hpcm h0m (by simpa only [hnat] using hreq)
          (Nat.le_max_left _ _) (Nat.le_max_left _ _) ⟨h.dynamicIvs, hEntryEnv, heapOom_noOrphan_of_perm _ hvm.2.1⟩
          (by simpa only [hnat] using ho.1), ho.2⟩

/-- Placement-generic export at the real upstream allocator interface. -/
theorem heapEncodeU64 (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface mpl)
    (value : BitVec 64) (initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_encode_u64_vec"
      (fun mpl => heapCallSpec mpl
        { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface }
        (fun m => [(.x0, value), (.x1, m.output)]) [] initial 1 (encodeU64VecResult value.toNat)) := by
  refine ⟨by decide, 14, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapEncodeU64_placed ctx (hAlloc mpl hpl) value initial
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_encode_u64_vec" = heapPl14.base := by
    have hlook : lookupBlockSym "rlp_encode_u64_vec" alloyRlpHeapMultiLib.blocks = some (14, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, heapPl14, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC14.rebase heapPl14.base (fun _ => none)) heapPl14.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapCallSpec heapMpl { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface }
        (fun m => [(.x0, value), (.x1, m.output)]) [] initial 1 (encodeU64VecResult value.toNat)))
  simpa only [Program.fnAddr_rebase, heapPC14_fnOff_0x0, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs
