module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowingError
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64FirstError
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64InitialStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every failing payload from the actual empty RawVec, through either the
first-error free bypass or first malloc, arbitrary repeated growth, the failed
scalar, real cleanup and RET. No successful-prefix or shape premise is needed. -/
theorem heapVecU64_initial_growing_error [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat) (hn : n < 2^59)
    (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (bytes : List UInt8) (entry s0 : State) (p oldData out : BitVec 64)
    (e : DecodeError) (he : decodeUIntItems 8 bytes.length bytes = .error e)
    (htotal : bytes.length ≤ n) (hb : bytes.length < 2^64)
    (hfit : p.toNat + bytes.length ≤ 2^64) (hsps : 32 ≤ s0.sp.toNat)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx22 : s0.readReg64 .x22 = 0#64)
    (hx1 : s0.readReg64 .x1 = s0.readReg64 .x23)
    (hx20 : s0.readReg64 .x20 = 1#64) (hx19 : s0.readReg64 .x19 = out)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((heapU64LoopLocals s0.sp p oldData 0 0 bytes.length ∗ inputBytes p bytes ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes) ∗
        memRegion (s0.sp + 40#64) 24 ∗ heapU64SavedRegs s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧
        sf.sp = s0.sp + 144#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ ∃ b' : MallocngBudget,
        HeapBudgetPost h n 0 b' ∧
        (Q ⊢ inputBytes p bytes ∗ memRegion s0.sp 144 ∗
          pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
          pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
          stackFrameAt s0.sp 1136 ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart b' h.dynamicIvs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h n s0 sf⌝) := by
  dsimp only
  cases bytes with
  | nil => simp [decodeUIntItems] at he
  | cons first tail =>
    rw [heap_items_cons] at he
    cases hd : decodeUInt 8 (first :: tail) with
    | error err =>
      simp only [hd, Except.bind, Bind.bind, Except.error.injEq] at he
      subst err
      have hpure := SepWP.lift_noSyscalls
        (prog := heapPC11.rebase heapPl11.base (fun _ => none))
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
        (heapVecU64_first_error_return entry s0 first tail p oldData out e hd hb hfit hsps
          hpc hrun hsp hcl hfp hx8 hx20 hx19 hx26 hx27 hx28 hv)
      have hpure' : SepWP _ _ _ _
          (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
            sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧ sf.sp = s0.sp + 144#64 ∧
            CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
            (inputBytes p (first :: tail) ∗ memRegion s0.sp 144 ∗
              pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
              pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
              memRegion (s0.sp - 32#64) 32)) :=
        SepWP.mono hpure (fun _ _ _ _ hout => ⟨⟨hout.1, hout.2.1⟩, hout.2.2⟩)
      refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hpure'
        (F := stackFrameAt (s0.sp - 32#64) 1104 ∗
          MallocngEnv h.iface h.γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
            h.tp h.brkStart h.budget h.dynamicIvs s0))) ?_
      · rw [memRegion_split (s0.sp + 40#64) 16 8 (by decide)]
        have hstack := heapU64_growth_scratch s0.sp
        rw [show (1136 : Nat) = 32 + 1104 by decide,
          stackFrameAt_split s0.sp 32 1104 (by decide), stackFrameAt_eq_memRegion s0.sp 32] at hstack
        refine Entails.trans ?_ (Entails.trans
          (sepConj_mono_left (Q := heapU64LoopLocals s0.sp p oldData 0 0 (first :: tail).length ∗
            inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 16 ∗
            memRegion (s0.sp + 56#64) 8 ∗ heapU64SavedRegs s0.sp entry ∗ memRegion out 40 ∗
            pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
            MallocngEnv h.iface h.γ
              (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
              h.tp h.brkStart h.budget h.dynamicIvs s0) (Entails.of_eq hstack)) ?_)
        all_goals sep_entail
      · intro sf Q hpcf hrunf hout
        rcases hout with ⟨⟨hvm, h0f, hspf, hcsf, hprocf⟩, hQ⟩
        refine ⟨h0f, hspf, hcsf, hprocf, h.budget, heapBudgetPost_unchanged h n, ?_⟩
        apply Entails.trans hQ
        have henv := heapVecU8_env_to_post h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) h.tp h.brkStart
          h.budget h.dynamicIvs s0 sf hprocf hvm.2.2.1 hvm.2.1
        rw [show (1136 : Nat) = 32 + 1104 by decide,
          stackFrameAt_split s0.sp 32 1104 (by decide), stackFrameAt_eq_memRegion s0.sp 32]
        refine Entails.trans ?_ (Entails.trans (sepConj_mono_right
          (P := inputBytes p (first :: tail) ∗ memRegion s0.sp 144 ∗
            pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
            pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
            memRegion (s0.sp - 32#64) 32 ∗ stackFrameAt (s0.sp - 32#64) 1104) henv) ?_)
        all_goals sep_entail
    | ok pair =>
      rcases pair with ⟨value, consumed⟩
      simp only [hd, Except.bind, Bind.bind] at he
      cases ht : decodeUIntItems 8 ((first :: tail).drop consumed).length
          ((first :: tail).drop consumed) with
      | ok values => simp only [ht, Except.bind, Bind.bind, reduceCtorEq] at he
      | error err =>
        simp only [ht, Except.bind, Bind.bind, Except.error.injEq] at he
        subst err
        have hp := heap_uint_progress 8 (first :: tail) value consumed hd
        have hrestnz : ((first :: tail).drop consumed).length ≠ 0 := by
          intro hz
          have hnil := List.eq_nil_of_length_eq_zero hz
          simp [hnil, decodeUIntItems] at ht
        have hstep := heapVecU64_initial_step h hAlloc n s0 first tail value consumed
          p oldData hd hb hpc hrun hsp hx8 hx22 hx1 hcl
        simp only [hrestnz, ↓reduceIte] at hstep
        apply MultiPlacedLib.seq_codeLoaded (mid := heapPl11.base + 420#64) hcl
        refine heapVecU8_seq_frame (heapVecU8_with_steps hstep) ?_
        intro sm Q hpcm hrunm hm
        rcases hm with ⟨hsteps, h8m, h22m, h1m, hstablem, data', h24m, hwf', hQ⟩
        apply SepWP.done hpcm hrunm
        intro hclm
        have hspm := hstablem.1
        rcases hstablem with ⟨_, h19m, h20m, h21m, h23m, h26m, h27m, h28m, hfpm, hvm, hprocm⟩
        have hbt : ((first :: tail).drop consumed).length < 2^64 := by
          simp only [List.length_drop] at *; omega
        have haddr : (p + BitVec.ofNat 64 consumed).toNat +
            ((first :: tail).drop consumed).length ≤ 2^64 := by
          have hc : consumed < 2^64 := by omega
          have hsum : p.toNat + consumed < 2^64 := by
            simp only [List.length_drop] at hrestnz
            omega
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
            Nat.mod_eq_of_lt hsum, List.length_drop]
          omega
        let b' := mallocngAllocBudget true 32 h.budget
        have hbudget' : HeapBudgetPost h n (8 * 4) b' :=
          heapBudgetPost_alloc h n 32 (by decide) (by unfold heapMaxRequest; omega)
        have hpre : Q ∗ (memRegion (s0.sp + 40#64) 24 ∗ heapU64SavedRegs s0.sp entry ∗
            memRegion out 40 ∗ pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1) ⊢
            ∃∗ ivsm : List (BitVec 64 × Nat),
              ⌜MallocngNoOrphanMappings h.dynamicIvs ivsm s0.mem sm.mem⌝ ∗
              (((heapU64LoopMemory h sm.sp (p + BitVec.ofNat 64 consumed) data' 4
                1 (unpack64 (BitVec.ofNat 64 value)) ((first :: tail).drop consumed) ∗
                MallocngEnv h.iface h.γ
                  (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
                  h.tp h.brkStart b' ivsm sm) ∗
                memRegion (sm.sp + 40#64) 24 ∗ heapU64SavedRegs sm.sp entry ∗ memRegion out 40 ∗
                pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1) ∗
                inputBytes p ((first :: tail).take consumed)) := by
          apply Entails.trans (sepConj_mono_left hQ)
          unfold MallocngPostEnv
          simp only [sepExists_sepConj_right, sepExists_sepConj_left]
          apply Entails.sepExists_mono
          intro ivsm
          rw [hspm]
          sep_entail
        apply SepWP.weaken_pre hpre
        apply SepWP.exists_elim
        intro ivsm
        apply SepWP.pure_elim
        intro hno
        have hloop := heapVecU64_growing_error h hAlloc n hn hmax
          ((first :: tail).drop consumed).length ((first :: tail).drop consumed) entry sm
          (p + BitVec.ofNat 64 consumed) data' out 4 1
          (unpack64 (BitVec.ofNat 64 value)) b' ivsm e ht (Nat.le_refl _)
          (by decide) (by decide) (by decide)
          (by simp only [List.length_drop, List.length_cons] at *; omega)
          (by simp [unpack64_length]) hbudget' hwf' hbt haddr (by rw [hspm]; exact hsps)
          hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
          (by rw [hfpm, hspm]; exact hfp) h8m h22m h24m
          (h1m.trans (hx1.trans h23m.symm)) (h20m.trans hx20) (h19m.trans hx19)
          (h26m.trans hx26) (h27m.trans hx27) (h28m.trans hx28) (hvm.trans hv) hclm
        refine SepWP.mono (heapVecU8_frame
          (F := inputBytes p ((first :: tail).take consumed)) hloop) ?_ ?_
        · intro sf R hpcf hrunf hout
          rcases hout with ⟨R', ⟨h0f, hspf, hcsf, hprocf, b'', hbudgetf, hR'⟩, hR⟩
          have hproc : MallocngProcPreserved s0 sf := by
            unfold MallocngProcPreserved at *
            simp_all
          refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc, b'', hbudgetf, ?_⟩
          apply Entails.trans hR
          apply Entails.trans (sepConj_mono_left hR')
          rw [hspm]
          have henv := heapVecU8_postEnv_trans h.iface h.γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) h.tp h.brkStart
            b'' h.dynamicIvs ivsm s0 sm sf hno
          refine Entails.trans ?_ (Entails.trans
            (sepConj_mono_right (P := inputBytes p (first :: tail) ∗ memRegion s0.sp 144 ∗
              pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
              pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
              stackFrameAt s0.sp 1136) henv) ?_)
          all_goals
            rw [heapU64_input_split (first :: tail) p consumed hp.2.1]
            sep_entail
        · intro sf R hs hoom
          simp only [satisfies_pure_sepConj] at hoom ⊢
          exact ⟨heapAllocatorTerminalOom_prefix heapMpl h n
            (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
            rfl hsteps hno hoom.1, hoom.2⟩

end CaseStudies.AlloyRlp.Proofs
