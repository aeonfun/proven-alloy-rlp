module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64InitialLoop
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowingReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapU64ValueBytes_payload (values : List Nat) :
    heapU64ValueBytes values = ((values.map wordLE).flatten).map UInt8.toBitVec := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    simp only [heapU64ValueBytes_cons, List.map_cons, List.flatten_cons,
      List.map_append, wordLE_bytes, ih]

/-- Starting at the actual first-item cutpoint, every successful nonempty
payload runs first malloc, any number of real growth cycles, initialized word
stores, HeapOut transfer, full ABI/frame restoration and RET. The remaining
allocator outcome is exactly the reviewed reachable terminal-OOM witness. -/
theorem heapVecU64_initial_growing_success [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat) (hn : n < 2^59)
    (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (values : List Nat) (bytes : List UInt8) (entry s0 : State)
    (p oldData out : BitVec 64) (total suffix : Nat)
    (ho : decodeUIntItems 8 bytes.length bytes = .ok values)
    (hne : values ≠ []) (htotal : values.length ≤ n) (hcount : suffix ≤ total)
    (hb : bytes.length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx22 : s0.readReg64 .x22 = 0#64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 total)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 total)
    (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 suffix)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let payload := (values.map wordLE).flatten
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((heapU64LoopLocals s0.sp p oldData 0 0 bytes.length ∗ inputBytes p bytes ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes) ∗
        memRegion (s0.sp + 40#64) 24 ∗ heapU64SavedRegs s0.sp entry ∗ memRegion out 40)
      (fun sf Q =>
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 144#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ (data : BitVec 64) (capacity : Nat) (budget : MallocngBudget),
          capacity = tierCVecCapacity 4 0 values.length ∧
          HeapBudgetPost h n (8 * capacity) budget ∧
          (MallocngInitBlock h.iface h.γ).pureWf data (8 * capacity, payload.map UInt8.toBitVec) ∧
          (Q ⊢ memRegion s0.sp 144 ∗ inputBytes p bytes ∗
            pointsToBytes out ((heapRecord data.toNat capacity
              ⟨payload, values.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
            (MallocngInitBlock h.iface h.γ).interp data (8 * capacity, payload.map UInt8.toBitVec) ∗
            stackFrameAt s0.sp 1136 ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h n s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl11.base + 692#64) hcl
  have hl := heapVecU64_initial_growing_loop h hAlloc n hn hmax values bytes s0 p oldData
    ho hne htotal hb hpc hrun hsp hx8 hx22 (hx1.trans hx23.symm) hcl
  refine heapVecU8_seq_frame hl ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨h22m, h1m, hstablem, data, capacity, budget, h24m,
    hcapacity, hpos, hroom, hshape, hreq, hbudget, hwf, hQ⟩
  have hspm := hstablem.1
  rcases hstablem with ⟨_, h19m, h20m, h21m, h23m, h26m, h27m, h28m, hfpm, hvm, hprocm⟩
  have hcap : capacity < 2^63 := by unfold heapMaxRequest at hreq; omega
  apply SepWP.done hpcm hrunm
  intro hclm
  have ht := heapVecU64_allocated_success_return h s0 entry sm out
    (p + BitVec.ofNat 64 bytes.length) data capacity values.length total suffix
    (values.map wordLE).flatten budget h.dynamicIvs hcap hcount hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp)
    (h1m.trans hx1) (h19m.trans hx19) (h21m.trans hx21) h22m
    (h26m.trans hx26) (h27m.trans hx27) (h28m.trans hx28) (hvm.trans hv)
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame (F := inputBytes p bytes) ht)) ?_
  · apply Entails.trans (sepConj_mono_left hQ)
    rw [heapU64ValueBytes_payload, hspm]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨R', hret, hR⟩
    rcases hret with ⟨h0f, hspf, hcsf, hprocf, hR'⟩
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, ?_, data, capacity, budget,
      hcapacity, hbudget, by simpa only [heapU64ValueBytes_payload] using hwf, ?_⟩
    · unfold MallocngProcPreserved at *
      simp_all
    · apply Entails.trans hR
      apply Entails.trans (sepConj_mono_left hR')
      rw [hspm]
      dsimp only [MallocngInitBlock]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
