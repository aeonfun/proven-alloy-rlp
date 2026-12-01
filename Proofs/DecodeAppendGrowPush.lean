module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendCoreGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A proved core growth call composes with its pending-value push. This
internal composition rule retains the call's exact abnormal outcome and updates
its allocation/accounting frame across the real stores and loop branch. -/
theorem appendCore_grow_push [RlpTierCHeapPlaced] (h : HeapContext) (s0 : State)
    (vec cursor : BitVec 64) (capacity length remaining value allowance : Nat)
    (payload : List UInt8) (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (P : SepProp) (oom : State → SepProp)
    (hroom : length < capacity) (hb : remaining < 2^64) (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 value)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem)
    (hg : SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 524#64) s0 P
      (fun sm Q => appendChildReturnStable s0 sm ∧ sm.readReg64 .x2 = vec ∧
        sm.readReg64 .x19 = s0.readReg64 .x19 ∧ sm.readReg64 .x20 = s0.readReg64 .x20 ∧
        sm.readReg64 .x21 = vec ∧ sm.readReg64 .x22 = s0.readReg64 .x22 ∧
        ∃ data : BitVec 64, MallocngCallAccounting 16 allowance s0 sm ∧
          (Q ⊢ appendRawVec vec data capacity length ∗ tierCOwnedVec h data 8 8 length capacity payload ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            MallocngPostEnv h.iface h.γ
              (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
              h.tp h.brkStart budget ivs s0 sm ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes)) oom) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none))
      (tchPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      (P ∗ ((s0.sp + 8#64) ↦₆₄ cursor) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining))
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        appendChildReturnStable s0 sf ∧ sf.readReg64 .x2 = vec ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x21 = vec ∧
        ∃ data : BitVec 64, MallocngCallAccounting 16 allowance s0 sf ∧
          (Q ⊢ appendRawVec vec data capacity (length + 1) ∗
            tierCOwnedVec h data 8 8 (length + 1) capacity (payload ++ wordLE value) ∗
            ((s0.sp + 8#64) ↦₆₄ cursor) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            MallocngPostEnv h.iface h.γ
              (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
              h.tp h.brkStart budget ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes)) oom := by
  apply MultiPlacedLib.seq_codeLoaded (mid := tchPl0.base + 524#64) hcl
  refine heapVecU8_seq_frame
    (F := ((s0.sp + 8#64) ↦₆₄ cursor) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining)) hg ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hstable, h2m, h19m, h20m, h21m, h22m, data, hac, hQ⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspm := hstable.1
  have hspmAligned : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have ht := appendCore_owned_grown_push_preserved h sm payload vec data cursor capacity length
    remaining value hroom hb hpcm hrunm hspmAligned h2m h21m (h22m.trans hx22) (h20m.trans hx20)
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht
    (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      MallocngPostEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart budget ivs s0 sm ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
  · apply Entails.trans (sepConj_mono_left hQ)
    simp only [hspm]
    sep_entail
  · intro sf Qf hpcf hrunf hf
    rcases hf with ⟨⟨hnsp, h8f, hitem⟩, hQf⟩
    have hproc : MallocngProcPreserved sm sf := (appendItemStable_to_return hitem).2.2.2.2.2.2.2.2
    refine ⟨h8f, appendChildReturnStable_trans hstable (appendItemStable_to_return hitem),
      hitem.2.2.2.1.trans h2m, hitem.2.2.2.2.1.trans h19m, hitem.2.2.2.2.2.1.trans h21m, data,
      heapVecU8_callAccounting_resume hac hproc hnsp.2.1, ?_⟩
    have he := heapVecU8_postEnv_resume h.iface h.γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
      h.tp h.brkStart budget ivs s0 sm sf hproc hnsp.2.2.1 hnsp.2.1
    apply Entails.trans hQf
    simp only [hspm]
    apply Entails.trans (Q := MallocngPostEnv h.iface h.γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
      h.tp h.brkStart budget ivs s0 sm ∗
      (appendRawVec vec data capacity (length + 1) ∗
      tierCOwnedVec h data 8 8 (length + 1) capacity (payload ++ wordLE value) ∗
      ((s0.sp + 8#64) ↦₆₄ cursor) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes)) (by sep_entail)
    apply Entails.trans (sepConj_mono_left he)
    sep_entail

end CaseStudies.AlloyRlp.Proofs
