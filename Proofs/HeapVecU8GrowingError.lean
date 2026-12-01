module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8LoopCleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Initial malloc, arbitrary repeated growth, then a malformed child,
actual free and RET. No partially initialized vector survives the error.
The only allocator premise is hAlloc; terminal OOM is witnessed at the
actual reachable allocator entry, regardless of the later decoding error. -/
theorem heapVecU8_initial_growing_error [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat) (hn : n < 2^59)
    (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (values : List UInt8) (first : UInt8) (tail : List UInt8)
    (entry s0 : State) (p oldData out : BitVec 64)
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hne : values ≠ []) (htotal : values.length ≤ n)
    (hb : (heapU8WireList values ++ first :: tail).length < 2^64)
    (hfit : p.toNat + (heapU8WireList values ++ first :: tail).length ≤ 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8WireList values ++ first :: tail).length)
    (hx21 : s0.readReg64 .x21 = 0#64)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx19 : s0.readReg64 .x19 = 1#64) (hx22 : s0.readReg64 .x22 = out)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((heapU8LoopLocals s0.sp p oldData 0 0
          (heapU8WireList values ++ first :: tail).length ∗
        pointsToBytesRO p ((heapU8WireList values ++ first :: tail).map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes) ∗
        memRegion (s0.sp + 40#64) 24 ∗ heapU8SavedRegs s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧
        sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ ∃ b' : MallocngBudget,
        HeapBudgetPost h n 0 b' ∧
        (Q ⊢ inputBytes p (heapU8WireList values ++ first :: tail) ∗
          memRegion s0.sp 128 ∗
          pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
          pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
          stackFrameAt s0.sp 1120 ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart b' h.dynamicIvs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h n s0 sf⌝) := by
  dsimp only
  have hg := heapVecU8_initial_growing_prefix h hAlloc n hn hmax values (first :: tail)
    s0 p oldData hne htotal hb hpc hrun hsp hx8 hx21 hcl
  dsimp only at hg
  simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hg
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 380#64) hcl
  refine heapVecU8_seq_frame hg ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨h8m, h21m, hstablem, hpushregs, data, capacity, b,
    hpos, hroom, hshape, hreq, hbudget, hwf, hQ⟩
  rcases hstablem with ⟨h19m, h23m, hfpm, hspm, h22m, h25m, h26m, h27m, h28m, hvm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hpre : Q ∗ (memRegion (s0.sp + 40#64) 24 ∗ heapU8SavedRegs s0.sp entry ∗
      memRegion out 40 ∗ pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1) ⊢
      ∃∗ ivsm : List (BitVec 64 × Nat),
        ⌜MallocngNoOrphanMappings h.dynamicIvs ivsm s0.mem sm.mem⌝ ∗
        (((heapU8LoopMemory h sm.sp (p + BitVec.ofNat 64 (heapU8WireList values).length)
          data capacity (values.map UInt8.toBitVec) (first :: tail) ∗
          MallocngEnv h.iface h.γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
            h.tp h.brkStart b ivsm sm) ∗
          memRegion (sm.sp + 40#64) 24 ∗ heapU8SavedRegs sm.sp entry ∗
          memRegion out 40 ∗ pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1) ∗
          pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec)) := by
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
  have hbad : (first :: tail).length < 2^64 := by
    simp only [List.length_append] at hb
    omega
  have haddr : (p + BitVec.ofNat 64 (heapU8WireList values).length).toNat +
      (first :: tail).length ≤ 2^64 := by
    have hlen : (heapU8WireList values).length < 2^64 := by
      simp only [List.length_append, List.length_cons] at hb
      omega
    have hsum : p.toNat + (heapU8WireList values).length < 2^64 := by
      simp only [List.length_append, List.length_cons] at hfit
      omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
      Nat.mod_eq_of_lt hsum]
    simp only [List.length_append] at hfit
    omega
  have hc : capacity < 2^64 := by
    unfold heapMaxRequest at hreq
    omega
  have hfree := heapVecU8_loop_error_return h hAlloc n entry sm first tail
    (p + BitVec.ofNat 64 (heapU8WireList values).length) data out capacity
    (values.map UInt8.toBitVec) b ivsm e he hpos hc hbudget hwf hbad haddr hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) hclm
    (by rw [hfpm, hfp, hspm]) h8m (h19m.trans hx19) (h22m.trans hx22)
    (h25m.trans hx25) (h26m.trans hx26) (h27m.trans hx27) (h28m.trans hx28) (hvm.trans hv)
  dsimp only at hfree
  refine SepWP.mono (heapVecU8_frame
    (F := pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec)) hfree) ?_
  intro sf R hpcf hrunf hf
  rcases hf with ⟨R', ⟨h0f, hspf, hcsf, hprocf, hbudgetf, hR'⟩, hR⟩
  have hproc : MallocngProcPreserved s0 sf := by
    unfold MallocngProcPreserved at *
    simp_all
  refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
    mallocngFreeBudget false capacity b, hbudgetf, ?_⟩
  apply Entails.trans hR
  apply Entails.trans (sepConj_mono_left hR')
  rw [hspm]
  have he := heapVecU8_postEnv_trans h.iface h.γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) h.tp h.brkStart
    (mallocngFreeBudget false capacity b) h.dynamicIvs ivsm s0 sm sf hno
  refine Entails.trans ?_ (Entails.trans
    (sepConj_mono_right (P := inputBytes p (heapU8WireList values ++ first :: tail) ∗
      memRegion s0.sp 128 ∗
      pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
      pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
      stackFrameAt s0.sp 1120) he) ?_)
  all_goals
    unfold inputBytes
    rw [List.map_append, pointsToBytesRO_append]
    simp only [List.length_map]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
