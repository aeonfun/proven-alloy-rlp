module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendCoreNoAlloc
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWrapperPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

structure AppendCoreVecMemory where
  input : BitVec 64
  cursor : BitVec 64
  output : BitVec 64
  vec : BitVec 64
  sp : BitVec 64

def appendCoreListSpec (h : HeapContext) (bytes payload : List UInt8) (header : Header) (off : Nat)
    (data : BitVec 64) (capacity length : Nat) : Spec AppendCoreVecMemory where
  pre := fun m s =>
    ⌜s.readReg64 .x0 = m.output ∧ s.readReg64 .x1 = m.cursor ∧ s.readReg64 .x2 = m.vec ∧
      s.sp = m.sp ∧ 144 ≤ m.sp.toNat ∧ bytes.length < 2^64 ∧ m.input.toNat + bytes.length ≤ 2^64⌝ ∗
    inputBytes m.input bytes ∗ (m.cursor ↦₆₄ m.input) ∗
      ((m.cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ memRegion (m.sp - 144#64) 144 ∗
      memRegion m.output 24 ∗ tierCOwnedVec h data 8 8 length capacity payload ∗
      appendRawVec m.vec data capacity length
  post := fun m s0 sf =>
    ⌜MallocngProcPreserved s0 sf⌝ ∗
      (∃∗ tag : Nat, ⌜AppendReturnTag
          (appendUIntItems ((bytes.drop off).take header.payloadLength).length
            ((bytes.drop off).take header.payloadLength)) tag⌝ ∗
        inputBytes m.input bytes ∗
        (m.cursor ↦₆₄ (m.input + BitVec.ofNat 64 (off + header.payloadLength))) ∗
        ((m.cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
        (m.output ↦₆₄ BitVec.ofNat 64 tag) ∗ memRegion (m.output + 8#64) 16 ∗
        memRegion (m.sp - 144#64) 144 ∗
        tierCOwnedVec h data 8 8 (length +
          (appendUIntItems ((bytes.drop off).take header.payloadLength).length
            ((bytes.drop off).take header.payloadLength)).values.length) capacity
          (payload ++ ((appendUIntItems ((bytes.drop off).take header.payloadLength).length
            ((bytes.drop off).take header.payloadLength)).values.map wordLE).flatten) ∗
        appendRawVec m.vec data capacity (length +
          (appendUIntItems ((bytes.drop off).take header.payloadLength).length
            ((bytes.drop off).take header.payloadLength)).values.length))

/-- The complete no-allocation core certificate in callable form, derived
from the proved header, arbitrary payload loop and actual RET paths. -/
theorem appendCore_list_noalloc_spec [RlpTierCHeapPlaced] (h : HeapContext)
    (bytes payload : List UInt8) (header : Header) (off : Nat) (data : BitVec 64) (capacity length : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true) (hn : 0 < header.payloadLength)
    (hroom : length + (appendUIntItems ((bytes.drop off).take header.payloadLength).length
      ((bytes.drop off).take header.payloadLength)).values.length ≤ capacity) :
    subroutine_ok (tchPurePC0.rebase tchPl0.base (fun _ => none)) tchPl0.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (appendCoreListSpec h bytes payload header off data capacity length)) := by
  apply subroutine_ok_of_steps_outcome
  intro m R s0 hpc hrun hpre hsp hcl0
  have hpre' : s0.mem ⊨ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem⌝ ∗
      ((appendCoreListSpec h bytes payload header off data capacity length).pre m s0 ∗ R) := by
    have hswap :
        (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
          (appendCoreListSpec h bytes payload header off data capacity length)).pre m s0 ∗ R =
          ⌜alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem⌝ ∗
            ((appendCoreListSpec h bytes payload header off data capacity length).pre m s0 ∗ R) := by
      dsimp only [MultiPlacedLib.withCodeLoaded]
      ac_rfl
    exact hswap ▸ hpre
  rw [satisfies_pure_sepConj] at hpre'
  rcases hpre' with ⟨hcl, hmem⟩
  dsimp only [appendCoreListSpec] at hmem
  rw [sepConj_assoc, satisfies_pure_sepConj] at hmem
  rcases hmem with ⟨⟨h0, h1, h2, hsm, hfloor, hb, hptr⟩, hmem⟩
  have hwp := appendCore_list_noalloc_pure h s0 bytes payload header off m.input m.cursor m.output
    m.vec data capacity length ho hl hn hroom hb hptr (by simpa only [hsm] using hfloor)
    hpc hrun hsp h0 h1 h2 hcl
  have hmem' : s0.mem ⊨
      (inputBytes m.input bytes ∗ (m.cursor ↦₆₄ m.input) ∗
        ((m.cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ memRegion (s0.sp - 144#64) 144 ∗
        memRegion m.output 24 ∗ tierCOwnedVec h data 8 8 length capacity payload ∗
        appendRawVec m.vec data capacity length) ∗ R := by simpa only [hsm] using hmem
  obtain ⟨sf, hs, hout⟩ := SepWP.to_reaches_pc hwp hmem' hcl0
  rcases hout with ⟨hpcf, hrunf, Q, hQ, hInv, hEnt⟩ | ⟨_, hoom⟩
  · refine ⟨sf, hs, Or.inl ⟨⟨hpcf, hInv.1, hrunf⟩, ⟨hInv.1, hInv.2.1⟩, ?_⟩⟩
    have hQ' := Satisfies.mono (sepConj_mono_left (Entails.pure_right hInv.2.2 hEnt)) hQ
    simpa only [MultiPlacedLib.withCodeLoaded, appendCoreListSpec, appendCoreNoAllocPost, hsm] using hQ'
  · exact False.elim (not_satisfies_false_sepConj hoom)

theorem appendCore_list_noalloc_cross [RlpTierCHeapPlaced] (h : HeapContext)
    (bytes payload : List UInt8) (header : Header) (off : Nat) (data : BitVec 64) (capacity length : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true) (hn : 0 < header.payloadLength)
    (hroom : length + (appendUIntItems ((bytes.drop off).take header.payloadLength).length
      ((bytes.drop off).take header.payloadLength)).values.length ≤ capacity) :
    subroutine_ok (tchPurePC11.rebase tchPl11.base (fun _ => none)) tchPl0.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (appendCoreListSpec h bytes payload header off data capacity length)) := by
  have hc := appendCore_list_noalloc_spec h bytes payload header off data capacity length ho hl hn hroom
  have hcl : subroutine_ok
      (alloyRlpTierCHeapMultiLib.blockProgram tchMpl 0 (fun _ => none) (fun _ => none) noSyscalls)
      tchPl0.base (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (appendCoreListSpec h bytes payload header off data capacity length)) := hc
  exact MultiPlacedLib.subroutine_ok_of_block_hooks (by decide) hcl
    (by intro pc; rw [MultiPlacedLib.externAt?_blockProgram_none]
        change none = (tchPurePC11.rebase tchPl11.base (fun _ => none)).externAt? pc
        exact (PlacedLib.externAt?_program_rebase_none _ _ _ _).symm) rfl

end CaseStudies.AlloyRlp.Proofs
