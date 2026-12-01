module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowingSuccess
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64HeaderPure
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8FirstContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Full successful nonempty-list machine path, from the exported decoder
entry through its actual RET. This theorem explicitly retains the sparse
allocator address record; it does not assert the unresolved reviewed-base
bridge for an arbitrary interface. No alternate export contract is defined. -/
theorem heapVecU64_header_growing_success [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl)
    (s0 : State) (bytes payload : List UInt8) (values : List Nat) (header : Header) (off : Nat)
    (p out : BitVec 64)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hvalues : values ≠ [])
    (hp : (bytes.drop off).take header.payloadLength = payload)
    (hd : decodeUIntItems 8 payload.length payload = .ok values)
    (hn : bytes.length < 2^59) (hmax : heapMaxRequest bytes.length ≤ MallocngMaxAllocSize)
    (_hfit : p.toNat + bytes.length ≤ 2^64)
    (hpc : s0.pc = heapPl11.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((inputBytes p bytes ∗ memRegion (s0.sp - 8192#64) 8192) ∗ memRegion out 40 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ (data : BitVec 64) (capacity : Nat) (b : MallocngBudget),
          capacity = tierCVecCapacity 4 0 values.length ∧
          HeapBudgetPost h bytes.length (8 * capacity) b ∧
          (MallocngInitBlock h.iface h.γ).pureWf data
            (8 * capacity, ((values.map wordLE).flatten).map UInt8.toBitVec) ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 8192#64) 8192 ∗
            pointsToBytes out ((heapRecord data.toNat capacity
              ⟨(values.map wordLE).flatten, values.length, off + header.payloadLength, 0⟩).map UInt8.toBitVec) ∗
            (MallocngInitBlock h.iface h.γ).interp data (8 * capacity, ((values.map wordLE).flatten).map UInt8.toBitVec) ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart b h.dynamicIvs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h bytes.length s0 sf⌝) := by
  dsimp only
  have hwirepos : 0 < payload.length := by
    cases payload with
    | nil => simp [decodeUIntItems] at hd; exact False.elim (hvalues hd)
    | cons first tail => simp
  have hnonempty : 0 < header.payloadLength := by
    have hh := congrArg List.length hp
    simp only [List.length_take] at hh
    omega
  have hbound := heapU8ListHeaderShape_bounds
    (heapU8ListHeaderShape_of_decode bytes header off ho hl hnonempty)
  have hlenpay : header.payloadLength = (payload).length := by
    have hh := congrArg List.length hp
    simp only [List.length_take, List.length_drop] at hh
    omega
  let preBytes := bytes.take off
  let suffix := (bytes.drop off).drop header.payloadLength
  have hprefix : preBytes.length = off := by simp only [preBytes, List.length_take]; omega
  have hsplit : bytes = preBytes ++ (payload ++ suffix) := by
    calc
      bytes = preBytes ++ bytes.drop off := (List.take_append_drop off bytes).symm
      _ = preBytes ++ ((bytes.drop off).take header.payloadLength ++ suffix) := by
        exact congrArg (fun xs => preBytes ++ xs)
          (List.take_append_drop header.payloadLength (bytes.drop off)).symm
      _ = _ := by rw [hp]
  have hinput : inputBytes p bytes = inputBytes p preBytes ∗
      inputBytes (p + BitVec.ofNat 64 off) (payload) ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 (payload).length) suffix := by
    simp only [hsplit, inputBytes, List.map_append, pointsToBytesRO_append,
      List.length_map, hprefix]
  have hbytes : bytes.length < 2^64 := by omega
  have htotal : values.length ≤ bytes.length := by
    have hv := heap_items_length 8 payload.length payload values hd
    omega
  have hwire : (payload).length < 2^64 := by omega
  have hcount : bytes.length - off - header.payloadLength ≤ bytes.length := by omega
  have hconsumed : bytes.length - (bytes.length - off - header.payloadLength) =
      off + header.payloadLength := by omega
  have henter := SepWP.lift_noSyscalls
    (prog := heapPC11.rebase heapPl11.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapVecU64_pure_list_enter s0 bytes header off p out ho hl hnonempty hbytes
      hpc hrun hsp hx0 hx1 hx2)
  have henter' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (heapPC11.rebase heapPl11.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧ heapU64EntryRegs s0 sm out bytes.length
          header.payloadLength (bytes.length - off - header.payloadLength))
        (inputBytes p bytes ∗
          heapU64LoopLocals (s0.sp - 144#64) (p + BitVec.ofNat 64 off)
            8#64 0 0 header.payloadLength ∗
          memRegion (s0.sp - 104#64) 24 ∗ heapU64SavedRegs (s0.sp - 144#64) s0)) :=
    SepWP.mono (heapVecU8_with_steps henter)
      (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1, ht.2.2.1⟩, ht.2.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl11.base + 420#64) hcl
  refine SepWP.bind_sepPost (SepWP.mono henter' (fun _ _ _ _ ht => ht))
    (F := memRegion out 40 ∗ memRegion (s0.sp - 8192#64) 8048 ∗
      MallocngEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        h.tp h.brkStart h.budget h.dynamicIvs s0) ?_ ?_
  · rw [memRegion_split_sub s0.sp 8192 8048 144]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hsteps, hvm, hspm, hfpm, h1m, h2m, h8m, h19m, h20m, h21m, h22m,
      h23m, h24m, h25m, h26m, h27m, h28m, hvecm, hprocm⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspal : sm.spAligned = true := by
      unfold State.spAligned at *
      rw [hspm]
      bv_arith
    have hg := heapVecU64_initial_growing_success h hAlloc bytes.length hn hmax values payload s0 sm
      (p + BitVec.ofNat 64 off) 8#64 out bytes.length
      (bytes.length - off - header.payloadLength) hd hvalues htotal hcount hwire hpcm hrunm hspal
      (by simpa only [hlenpay] using h8m) h22m h1m h23m h19m h21m
      h26m h27m h28m hvecm hclm
    dsimp only at hg
    have hscratch : memRegion (s0.sp - 8192#64) 8048 =
        memRegion (s0.sp - 8192#64) 6912 ∗ stackFrameAt sm.sp 1136 := by
      rw [show (8048 : Nat) = 6912 + 1136 by decide,
        memRegion_split _ 6912 1136 (by decide), stackFrameAt_eq_memRegion sm.sp 1136]
      congr 2
      rw [hspm]
      bv_arith
    let frame := inputBytes p preBytes ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 (payload).length) suffix ∗
      memRegion (s0.sp - 8192#64) 6912
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := frame)
      (SepWP.mono hg (fun _ _ _ _ ht => ht) ?_) ?_)
    · rw [hinput, hscratch, ← heapU64_growth_scratch]
      rw [hspm, ← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart h.budget
        h.dynamicIvs s0 sm hprocm hvm.2.2.1]
      simp only [frame, hlenpay]
      have ha : s0.sp - 144#64 + 40#64 = s0.sp - 104#64 := by bv_arith
      rw [ha]
      unfold inputBytes
      sep_entail
    · intro sf R hs hoom
      simp only [satisfies_pure_sepConj] at hoom ⊢
      exact ⟨heapAllocatorTerminalOom_prefix heapMpl h bytes.length
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
        rfl hsteps (heapOom_noOrphan_of_perm _ hvm.2.1) hoom.1, hoom.2⟩
    · intro sf R hpcf hrunf hf
      apply SepWP.done hpcf hrunf
      rcases hf with ⟨h0f, hspf, hcsf, hprocf, data, capacity, b,
        hcapacity, hbudget, hwf, hR⟩
      have hproc : MallocngProcPreserved s0 sf := by
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨h0f, by rw [hspm] at hspf; simpa only [BitVec.sub_add_cancel] using hspf,
        hcsf, hproc, data, capacity, b, hcapacity, hbudget, hwf, ?_⟩
      apply Entails.trans (sepConj_mono_left hR)
      rw [hconsumed, hspm, heapVecU8_postEnv_prefix h.iface h.γ _ h.tp h.brkStart b
        h.dynamicIvs s0 sm sf hvm.2.1]
      rw [hinput, memRegion_split_sub s0.sp 8192 8048 144, hscratch]
      simp only [frame, hspm]
      unfold inputBytes
      sep_entail

end CaseStudies.AlloyRlp.Proofs
