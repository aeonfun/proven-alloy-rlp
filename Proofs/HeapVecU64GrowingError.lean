module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64LoopCleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- An arbitrary malformed payload from an allocated iteration: execute all
accepted predecessors, any real reallocations, the failed scalar, stock free,
and the decoder RET. The only alternative is the reviewed reachable terminal
allocator OOM. No canonical-prefix representation is assumed. -/
theorem heapVecU64_growing_error [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat) (hn : n < 2^59)
    (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (fuel : Nat) (bytes : List UInt8) (entry s0 : State) (p data out : BitVec 64)
    (capacity length : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (e : DecodeError)
    (he : decodeUIntItems 8 bytes.length bytes = .error e) (hf : bytes.length ≤ fuel)
    (hpos : 0 < capacity) (hroom : length ≤ capacity)
    (hshape : capacity ≤ 2 * length + 4) (htotal : length + bytes.length ≤ n)
    (hbytes : bs.length = 8 * length)
    (hbudget : HeapBudgetPost h n (8 * capacity) b)
    (hwf : (MallocngInitBlock h.iface h.γ).pureWf data (8 * capacity, bs))
    (hb : bytes.length < 2^64) (hfit : p.toNat + bytes.length ≤ 2^64)
    (hsps : 32 ≤ s0.sp.toNat)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx24 : s0.readReg64 .x24 = data)
    (hx1 : s0.readReg64 .x1 = s0.readReg64 .x23)
    (hx20 : s0.readReg64 .x20 = 1#64) (hx19 : s0.readReg64 .x19 = out)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((heapU64LoopMemory h s0.sp p data capacity length bs bytes ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0) ∗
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
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart b' ivs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h n s0 sf ivs⌝) := by
  dsimp only
  induction fuel generalizing bytes s0 p data capacity length bs b ivs with
  | zero =>
    have hz : bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst bytes
    simp [decodeUIntItems] at he
  | succ fuel ih =>
    cases bytes with
    | nil => simp [decodeUIntItems] at he
    | cons first tail =>
      rw [heap_items_cons] at he
      cases hd : decodeUInt 8 (first :: tail) with
      | error err =>
        simp only [hd, Except.bind, Bind.bind, Except.error.injEq] at he
        subst err
        have hc : capacity < 2^64 := by omega
        have hend := heapVecU64_loop_error_return h hAlloc n entry s0 first tail
          p data out capacity length bs b ivs e hd hpos hc hbudget hwf hb hfit hsps
          hpc hrun hsp hcl hfp hx8 hx20 hx19 hx26 hx27 hx28 hv
        refine SepWP.mono hend ?_
        intro sf Q hpcf hrunf hout
        rcases hout with ⟨h0f, hspf, hcsf, hprocf, hbudgetf, hQ⟩
        exact ⟨h0f, hspf, hcsf, hprocf, _, hbudgetf, hQ⟩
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
          have hstep := heapVecU64_allocated_step h hAlloc n hn hmax s0 first tail value consumed
            p data capacity length bs b ivs hd hpos hroom hshape
            (by simp only [List.length_cons] at htotal; omega) hbytes hbudget hwf
            hb hpc hrun hsp hx8 hx22 hx24 hx1 hcl
          simp only [hrestnz, ↓reduceIte] at hstep
          apply MultiPlacedLib.seq_codeLoaded (mid := heapPl11.base + 420#64) hcl
          refine heapVecU8_seq_frame (heapVecU8_with_steps hstep) ?_
          intro sm Q hpcm hrunm hm
          rcases hm with ⟨hsteps, h8m, h22m, h1m, hstablem, data', cap', b', h24m,
            hcapEq, hpos', hroom', hshape', hreq', hbudget', hwf', hQ⟩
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
          have hpre : Q ∗ (memRegion (s0.sp + 40#64) 24 ∗ heapU64SavedRegs s0.sp entry ∗
              memRegion out 40 ∗ pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1) ⊢
              ∃∗ ivsm : List (BitVec 64 × Nat),
                ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
                (((heapU64LoopMemory h sm.sp (p + BitVec.ofNat 64 consumed) data' cap'
                  (length + 1) (bs ++ unpack64 (BitVec.ofNat 64 value))
                  ((first :: tail).drop consumed) ∗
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
          have hloop := ih ((first :: tail).drop consumed) sm
            (p + BitVec.ofNat 64 consumed) data' cap' (length + 1)
            (bs ++ unpack64 (BitVec.ofNat 64 value)) b' ivsm ht
            (by simp only [List.length_drop, List.length_cons] at *; omega)
            hpos' hroom' hshape'
            (by simp only [List.length_drop, List.length_cons] at *; omega)
            (by simp only [List.length_append, unpack64_length]; omega)
            hbudget' hwf' hbt haddr (by rw [hspm]; exact hsps) hpcm hrunm
            (by simpa only [State.spAligned, hspm] using hsp)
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
              b'' ivs ivsm s0 sm sf hno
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
