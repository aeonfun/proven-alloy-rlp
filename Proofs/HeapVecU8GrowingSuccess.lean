module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingError
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Return
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Return

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``heapPC12 then some (.const ``heapPurePC12 us)
      else if n == ``Syscall.standard then some (.const ``noSyscalls us)
      else if n.getPrefix == ns && n.getString!.startsWith "heapPC12_" then
        some (.const (ns ++ Name.mkSimple
          (n.getString!.replace "heapPC12_" "heapPurePC12_")) us)
      else none
    | _ => none
  let .thmInfo ci ← getConstInfo ``heapVecU8_return | throwError "expected checked proof"
  liftTermElabM do
    addDecl (.thmDecl {
      name := ns ++ `heapVecU8_pure_return
      levelParams := ci.levelParams
      type := translate ci.type
      value := translate ci.value })

/-- The real success epilogue and RET, with every initialized/spare byte
and the state-indexed post-environment received from the growing loop. -/
theorem heapVecU8_allocated_success_return [RlpHeapPlaced] (h : HeapContext)
    (origin entry s0 : State) (out cursor data : BitVec 64)
    (capacity total suffix : Nat) (payload : List UInt8)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcap : capacity < 2^63) (hcount : suffix ≤ total)
    (hpc : s0.pc = heapPl12.base + 576#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 total) (hx2 : s0.readReg64 .x2 = out)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 suffix)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 payload.length)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((heapU8LoopMemory h s0.sp cursor data capacity (payload.map UInt8.toBitVec) [] ∗
        MallocngPostEnv h.iface h.γ A h.tp h.brkStart b ivs origin s0) ∗
        memRegion (s0.sp + 40#64) 24 ∗ heapU8SavedRegs s0.sp entry ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 128#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ memRegion s0.sp 128 ∗
          pointsToBytes out ((heapRecord data.toNat capacity
            ⟨payload, payload.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
          (MallocngInitBlock h.iface h.γ).interp data (capacity, payload.map UInt8.toBitVec) ∗
          stackFrameAt s0.sp 1120 ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart b ivs origin sf)) := by
  dsimp only
  have ht := SepWP.lift_noSyscalls
    (prog := heapPC12.rebase heapPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapVecU8_pure_return entry s0 out cursor data capacity payload.length total suffix
      payload hcap hcount hpc hrun hsp hx1 hx2 hx20 hx21 hx25 hx26 hx27 hx28 hv)
  have ht' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 128#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 128 ∗ pointsToBytes out ((heapRecord data.toNat capacity
          ⟨payload, payload.length, total - suffix, 0⟩).map UInt8.toBitVec))) :=
    SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht'
    (F := (MallocngInitBlock h.iface h.γ).interp data (capacity, payload.map UInt8.toBitVec) ∗
      stackFrameAt s0.sp 1120 ∗
      MallocngPostEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        h.tp h.brkStart b ivs origin s0))) ?_
  · unfold heapU8LoopMemory
    rw [← heapU8_growth_scratch]
    simp only [List.length_map, List.length_nil, List.map_nil, pointsToBytesRO_nil]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvm, h0f, hspf, hcsf, hprocf⟩, hR⟩
    refine ⟨h0f, hspf, hcsf, hprocf, ?_⟩
    apply Entails.trans hR
    have he := heapVecU8_postEnv_resume h.iface h.γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
      h.tp h.brkStart b ivs origin s0 sf hprocf hvm.2.2.1 hvm.2.1
    simp only [sepConj_assoc]
    repeat' (first | exact he | apply sepConj_mono_right)

/-- Actual initial malloc, arbitrary growth iterations, successful record
stores and RET. The live returned allocation owns its entire spare capacity;
OOM is the actual reachable allocator outcome allowed by the heap contract. -/
theorem heapVecU8_initial_growing_success [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat) (hn : n < 2^59)
    (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (values : List UInt8) (entry s0 : State) (p oldData out : BitVec 64)
    (total suffix : Nat) (hcount : suffix ≤ total)
    (hne : values ≠ []) (htotal : values.length ≤ n)
    (hb : (heapU8WireList values).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8WireList values).length)
    (hx21 : s0.readReg64 .x21 = 0#64)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 total)
    (hx22 : s0.readReg64 .x22 = out)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 suffix)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((heapU8LoopLocals s0.sp p oldData 0 0 (heapU8WireList values).length ∗
        pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes) ∗
        memRegion (s0.sp + 40#64) 24 ∗ heapU8SavedRegs s0.sp entry ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 128#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ (data : BitVec 64) (capacity : Nat) (b : MallocngBudget),
          0 < capacity ∧ values.length ≤ capacity ∧ capacity ≤ heapMaxRequest n ∧
          HeapBudgetPost h n capacity b ∧
          (MallocngInitBlock h.iface h.γ).pureWf data (capacity, values.map UInt8.toBitVec) ∧
          (Q ⊢ pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec) ∗
            memRegion s0.sp 128 ∗
            pointsToBytes out ((heapRecord data.toNat capacity
              ⟨values, values.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
            (MallocngInitBlock h.iface h.γ).interp data (capacity, values.map UInt8.toBitVec) ∗
            stackFrameAt s0.sp 1120 ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart b h.dynamicIvs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h n s0 sf⌝) := by
  dsimp only
  have hg := heapVecU8_initial_growing_prefix h hAlloc n hn hmax values [] s0 p oldData
    hne htotal (by simpa only [List.append_nil] using hb) hpc hrun hsp
    (by simpa only [List.append_nil] using hx8) hx21 hcl
  dsimp only at hg
  simp only [List.append_nil, List.length_nil, ↓reduceIte] at hg
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 576#64) hcl
  refine heapVecU8_seq_frame hg ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨h8m, h21m, hstablem, hpushregs, data, capacity, b,
    hpos, hroom, hshape, hreq, hbudget, hwf, hQ⟩
  rcases hstablem with ⟨h19m, h23m, hfpm, hspm, h22m, h25m, h26m, h27m, h28m, hvm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hc : capacity < 2^63 := by unfold heapMaxRequest at hreq; omega
  have ht := heapVecU8_allocated_success_return h s0 entry sm out
    (p + BitVec.ofNat 64 (heapU8WireList values).length) data capacity total suffix values b
    h.dynamicIvs hc hcount hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
    (hpushregs.arg1.trans hx23) (hpushregs.arg2.trans hx22) (hpushregs.suffix.trans hx20)
    h21m (h25m.trans hx25) (h26m.trans hx26) (h27m.trans hx27) (h28m.trans hx28) (hvm.trans hv)
  dsimp only at ht
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame
    (F := pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec)) ht)) ?_
  · apply Entails.trans (sepConj_mono_left hQ)
    rw [hspm]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨R', ⟨h0f, hspf, hcsf, hprocf, hR'⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      data, capacity, b, hpos, hroom, hreq, hbudget, hwf, ?_⟩
    apply Entails.trans hR
    apply Entails.trans (sepConj_mono_left hR')
    rw [hspm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
