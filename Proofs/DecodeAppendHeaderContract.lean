module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderWrapper
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendContract
public import ProofLib.Hoare.Hooks

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Frame a proved unchanged-vector wrapper execution into the reviewed heap
contract. The consumed word is unrestricted here, so empty-list success and
header errors share the same exact ownership/accounting argument. -/
theorem append_unchanged_contract [RlpTierCHeapPlaced] (h : HeapContext)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64)
    (capacity : Nat) (oldConsumed oldError : BitVec 64) (tag consumed : Nat)
    (hmodel : decodeAppendU64 (old.map BitVec.toNat) bytes =
      ⟨old.map BitVec.toNat, consumed, appendWrapperErrorCode tag⟩)
    (hwrap : subroutine_ok (tchPC11.rebase tchPl11.base (fun _ => none))
      ((tchPC11.rebase tchPl11.base (fun _ => none)).fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (appendHeaderWrapperProcessSpec bytes data capacity old.length tag consumed))) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h bytes old data capacity oldConsumed oldError)) := by
  dsimp only
  apply subroutine_ok_refine_frame hwrap
  intro m R s0 hp
  have hp0 := hp
  simp only [MultiPlacedLib.withCodeLoaded, tierCAppendSpec, tierCHeapCallSpec,
    sepConj_assoc, satisfies_pure_sepConj] at hp0
  rcases hp0 with ⟨htop, hmem⟩
  rcases htop with ⟨hargs, hdom, hsp, hfloor, houtdom, hresource⟩
  rcases hdom with ⟨hborrow, hcount, hcost⟩
  have hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem :=
    (extract_pure hmem).1
  have hshapeMem := hmem
  simp only [tierCOwnedVec, List.length_map] at hshapeMem
  have hshape :
      (((old.map BitVec.toNat).map wordLE).flatten).length = 8 * old.length ∧
      old.length ≤ capacity ∧ data ≠ 0#64 ∧ data.toNat % 8 = 0 ∧
      8 * capacity < 2^63 ∧ data.toNat + 8 * capacity ≤ 2^64 :=
    (extract_pure hshapeMem).1
  have hx0 := hargs (.x0, m.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, m.output) (by simp [decoderArgs])
  have hlen : bytes.length < 2^64 := by
    have hh := hborrow.2.2.1
    omega
  have hwrap : s0.readReg64 .x0 = m.input ∧
      s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length ∧
      s0.readReg64 .x2 = m.output ∧ s0.sp = m.sp ∧ 208 ≤ m.sp.toNat ∧ bytes.length < 2^64 := by
    refine ⟨hx0, hx1, hx2, hsp, ?_, hlen⟩
    unfold heapScratchBytes at hfloor
    omega
  let F := tierCOwnedVec h data 8 8 old.length capacity
      ((old.map BitVec.toNat).map wordLE).flatten ∗
    memRegion (m.sp - 8192#64) 7984 ∗ appendDataRest tchMpl ∗
    MallocngEnv h.iface h.γ (heapMallocngAddrs tchMpl) h.tp h.brkStart
      h.budget h.dynamicIvs s0
  refine ⟨m, F, Satisfies.mono ?_ hp, ?_⟩
  · dsimp only [MultiPlacedLib.withCodeLoaded, tierCAppendSpec, tierCHeapCallSpec,
      appendHeaderWrapperProcessSpec, appendHeaderWrapperSpec, F]
    rw [pure_sepConj_of_true hwrap]
    simp only [hcl, pure_true, sepConj_emp]
    simp only [heapScratchBytes]
    rw [append_record, memRegion_split_sub m.sp 8192 7984 208, append_heap_data]
    simp only [List.length_map, BitVec.ofNat_toNat, BitVec.setWidth_eq, heapScratchBytes]
    have hwords :
        ((m.output + 24#64) ↦₆₄ oldConsumed) ∗ ((m.output + 32#64) ↦₆₄ oldError) ⊢
        memRegion (m.output + 24#64) 16 := by
      rw [memRegion_split _ 8 8 (by decide), memRegion_eight, memRegion_eight]
      have ha : m.output + 24#64 + 8#64 = m.output + 32#64 := by bv_arith
      rw [ha]
      exact sepConj_mono
        (Entails.sepExists_right oldConsumed (Entails.refl _))
        (Entails.sepExists_right oldError (Entails.refl _))
    let G := inputBytes m.input bytes ∗ (m.output ↦₆₄ data) ∗
      ((m.output + 8#64) ↦₆₄ BitVec.ofNat 64 old.length) ∗
      ((m.output + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      memRegion (m.sp - 208#64) 208 ∗
      pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0 ∗ F ∗ R
    refine Entails.trans (Q := (((m.output + 24#64) ↦₆₄ oldConsumed) ∗
      ((m.output + 32#64) ↦₆₄ oldError)) ∗ G) ?_
      (Entails.trans (sepConj_mono_left hwords) ?_)
    · dsimp only [G, F]
      simp only [sepConj_assoc]
      apply Entails.pure_left
      intro _
      apply Entails.of_eq_explicit
      ac_rfl
    · dsimp only [G, F]
      apply Entails.of_eq_explicit
      ac_rfl
  · intro sf hq
    have hq0 := hq
    simp only [MultiPlacedLib.withCodeLoaded, appendHeaderWrapperProcessSpec,
      appendHeaderWrapperSpec, sepConj_assoc, satisfies_pure_sepConj] at hq0
    rcases hq0 with ⟨hns, hretproc, hspatial⟩
    rcases hretproc with ⟨hret, hproc⟩
    have hpost := append_no_growth_post h tchMpl m bytes old data capacity oldConsumed oldError
      s0 sf (by simp only [hmodel]) hshape.2.1 hcount hcost
      (by simpa only [hmodel] using hret) hproc hns.2.2.1 hns.2.1
    apply Satisfies.mono (sepConj_mono_left hpost)
    apply Satisfies.mono ?_ hspatial
    dsimp only [F]
    simp only [heapScratchBytes]
    rw [hmodel, append_record, memRegion_split_sub m.sp 8192 7984 208, append_heap_data]
    simp only [List.length_map, BitVec.ofNat_toNat, BitVec.setWidth_eq, heapScratchBytes]
    sep_entail

/-- Reissue every reviewed append clause after a proved header-error path. -/
theorem append_header_error_contract [RlpTierCHeapPlaced] (h : HeapContext)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64)
    (capacity : Nat) (oldConsumed oldError : BitVec 64) (tag : Nat) (ht : tag ≤ 9)
    (hmodel : decodeAppendU64 (old.map BitVec.toNat) bytes =
      ⟨old.map BitVec.toNat, 0, appendWrapperErrorCode tag⟩)
    (hcore : subroutine_ok (tchPurePC0.rebase tchPl0.base (fun _ => none)) tchPl0.base
      (appendCoreHeaderSpec bytes tag)) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h bytes old data capacity oldConsumed oldError)) := by
  exact append_unchanged_contract h bytes old data capacity oldConsumed oldError tag 0 hmodel
    (appendHeader_wrapper bytes data capacity old.length tag ht hcore)

end CaseStudies.AlloyRlp.Proofs
