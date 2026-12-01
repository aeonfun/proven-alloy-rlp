module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendListWrapper

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def appendListWrapperProcessSpec [RlpTierCHeapPlaced] (h : HeapContext) (bytes payload : List UInt8)
    (header : Header) (off : Nat) (data : BitVec 64) (capacity length : Nat) : Spec CallMemory where
  pre := (appendListWrapperSpec h bytes payload header off data capacity length).pre
  post := fun m s0 sf => ⌜ProofLib.NonSyscallPreserved s0 sf⌝ ∗
    (appendListWrapperSpec h bytes payload header off data capacity length).post m s0 sf

/-- Lift the entire wrapper execution, including header/child calls and all
stack and vector stores, to retain actual permissions and heap process state. -/
theorem appendListWrapper [RlpTierCHeapPlaced] (h : HeapContext) (bytes payload : List UInt8)
    (header : Header) (off : Nat) (data : BitVec 64) (capacity length : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true) (hn : 0 < header.payloadLength)
    (hroom : length + (appendUIntItems ((bytes.drop off).take header.payloadLength).length
      ((bytes.drop off).take header.payloadLength)).values.length ≤ capacity) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (appendListWrapperProcessSpec h bytes payload header off data capacity length)) := by
  dsimp only
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp hcl
  simp only [Program.fnAddr_rebase, tchPC11_fnOff_0x0, BitVec.add_zero] at hpc
  have hpure := appendListWrapper_pure h bytes payload header off data capacity length ho hl hn hroom
  dsimp only at hpure
  simp only [Program.fnAddr_rebase, tchPurePC11_fnOff_0x0, BitVec.add_zero] at hpure
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome hpure x R s0 hpc hrun hpre hsp
    (hcl.of_base_code rfl rfl)
  rcases hout with ⟨hret, hcc, hpost⟩ | ⟨_, hp⟩ | ⟨_, _, he⟩ | ⟨_, ho⟩
  · obtain ⟨hreal, hnsp⟩ := steps_lift_noSyscalls
      (prog := tchPC11.rebase tchPl11.base (fun _ => none))
      (fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hs hret.2.2
    exact ⟨sf, hreal, Or.inl ⟨hret, hcc, Satisfies.mono (sepConj_mono_left
      (Entails.pure_right hnsp (Entails.refl _))) hpost⟩⟩
  · exact False.elim (not_satisfies_false_sepConj hp)
  · exact False.elim (not_satisfies_false_sepConj he)
  · exact False.elim (not_satisfies_false_sepConj ho)

end CaseStudies.AlloyRlp.Proofs
