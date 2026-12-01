module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendListProcess
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendNoAllocPost
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete reviewed append contract for every successfully parsed nonempty
list whose maximal successful prefix fits the existing allocation. Earlier
successful values remain owned on child errors. No allocator hypothesis is used. -/
theorem append_list_noalloc_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64)
    (capacity : Nat) (oldConsumed oldError : BitVec 64) (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true) (hn : 0 < header.payloadLength)
    (hroom : (decodeAppendU64 (old.map BitVec.toNat) bytes).values.length ≤ capacity) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h bytes old data capacity oldConsumed oldError)) := by
  dsimp only
  let r := appendUIntItems ((bytes.drop off).take header.payloadLength).length
    ((bytes.drop off).take header.payloadLength)
  have hmodel : decodeAppendU64 (old.map BitVec.toNat) bytes =
      ⟨old.map BitVec.toNat ++ r.values, if r.error = 0 then off + header.payloadLength else 0, r.error⟩ := by
    simp only [decodeAppendU64, decodeBytesList, decodeBytes, ho, hl, Except.mapError, Except.bind,
      Bind.bind, show (true != true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hroomChild : old.length + r.values.length ≤ capacity := by
    rw [hmodel] at hroom
    simpa only [List.length_append, List.length_map] using hroom
  have hwrapper := appendListWrapper h bytes ((old.map BitVec.toNat).map wordLE).flatten
    header off data capacity old.length ho hl hn hroomChild
  apply subroutine_ok_refine_frame hwrapper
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
      s0.readReg64 .x2 = m.output ∧ s0.sp = m.sp ∧ 240 ≤ m.sp.toNat ∧ bytes.length < 2^64 ∧
      m.input.toNat + bytes.length ≤ 2^64 := by
    refine ⟨hx0, hx1, hx2, hsp, ?_, hlen, hborrow.2.2.2⟩
    unfold heapScratchBytes at hfloor
    omega
  let F := memRegion (m.sp - 8192#64) 7952 ∗ appendDataRest tchMpl ∗
    MallocngEnv h.iface h.γ (heapMallocngAddrs tchMpl) h.tp h.brkStart
      h.budget h.dynamicIvs s0
  refine ⟨m, F, Satisfies.mono ?_ hp, ?_⟩
  · dsimp only [MultiPlacedLib.withCodeLoaded, tierCAppendSpec, tierCHeapCallSpec,
      appendListWrapperProcessSpec, appendListWrapperSpec, F]
    rw [pure_sepConj_of_true hwrap]
    simp only [hcl, pure_true, sepConj_emp]
    simp only [heapScratchBytes]
    rw [append_record, memRegion_split_sub m.sp 8192 7952 240, append_heap_data]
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
      memRegion (m.sp - 240#64) 240 ∗
      pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0 ∗
      tierCOwnedVec h data 8 8 old.length capacity ((old.map BitVec.toNat).map wordLE).flatten ∗ F ∗ R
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
    simp only [MultiPlacedLib.withCodeLoaded, appendListWrapperProcessSpec,
      appendListWrapperSpec, sepConj_assoc, satisfies_pure_sepConj] at hq0
    rcases hq0 with ⟨hns, hretproc, hspatial⟩
    rcases hretproc with ⟨hret, hproc⟩
    have hpost := append_noalloc_post h tchMpl m bytes old data capacity oldConsumed oldError
      s0 sf hroom hcount hcost
      (by simpa only [hmodel] using hret) hproc hns.2.2.1 hns.2.1
    apply Satisfies.mono (sepConj_mono_left hpost)
    apply Satisfies.mono ?_ hspatial
    dsimp only [F]
    simp only [heapScratchBytes]
    rw [hmodel, append_record, memRegion_split_sub m.sp 8192 7952 240, append_heap_data]
    simp only [List.length_map, List.length_append, List.map_append, List.flatten_append,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, heapScratchBytes]
    dsimp only [r]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
