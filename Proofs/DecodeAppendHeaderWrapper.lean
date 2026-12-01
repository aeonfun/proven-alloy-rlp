module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWrapperPure
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

def appendHeaderWrapperSpec [RlpTierCHeapPlaced] (bytes : List UInt8)
    (data : BitVec 64) (capacity length tag : Nat) (consumed : Nat := 0) : Spec CallMemory where
  pre := fun m s =>
    ⌜s.readReg64 .x0 = m.input ∧ s.readReg64 .x1 = BitVec.ofNat 64 bytes.length ∧
      s.readReg64 .x2 = m.output ∧ s.sp = m.sp ∧ 208 ≤ m.sp.toNat ∧ bytes.length < 2^64⌝ ∗
    inputBytes m.input bytes ∗
    (m.output ↦₆₄ data) ∗ ((m.output + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
    ((m.output + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion (m.output + 24#64) 16 ∗
    memRegion (m.sp - 208#64) 208 ∗
    pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0
  post := fun m s0 sf =>
    ⌜sf.readReg64 .x0 = BitVec.ofNat 64 (appendWrapperErrorCode tag) ∧
      MallocngProcPreserved s0 sf⌝ ∗
    inputBytes m.input bytes ∗
    (m.output ↦₆₄ data) ∗ ((m.output + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
    ((m.output + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
    ((m.output + 24#64) ↦₆₄ BitVec.ofNat 64 consumed) ∗
    ((m.output + 32#64) ↦₆₄ BitVec.ofNat 64 (appendWrapperErrorCode tag)) ∗
    memRegion (m.sp - 208#64) 208 ∗
    pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0

/-- Compose a proved core header-error execution with the real wrapper BL,
jump-table dispatch, vector-record stores and RET. The owned vector storage
is never inspected, so its allocation token and spare bytes remain framed. -/
theorem appendHeader_wrapper_pure [RlpTierCHeapPlaced] (bytes : List UInt8)
    (data : BitVec 64) (capacity length tag : Nat) (ht : tag ≤ 9)
    (hcore : subroutine_ok (tchPurePC0.rebase tchPl0.base (fun _ => none)) tchPl0.base
      (appendCoreHeaderSpec bytes tag)) :
    let prog := tchPurePC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (appendHeaderWrapperSpec bytes data capacity length tag)) := by
  dsimp only
  wp_entry
  have hfloor : 208 ≤ a.sp.toNat := by assumption
  have hcalleeStack : 112 ≤ (a.sp - 96#64).toNat := by bv_arith
  wp_conv_pre => rw [memRegion_split_sub a.sp 208 112 96]
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  have hcall : tchPl11.base + 56#64 +
      (tchPl11.ρ "alloy_rlp::decode::decode_append::<u64>" - tchPl11.base - 56#64) =
        tchPl0.base := by
    have ha := decodeAppend_address 11
    change tchPl11.ρ _ = _ at ha
    rw [ha]; bv_arith
  simp only [hcall]
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m
  wp_call (appendCoreHeader_pure_cross bytes tag hcore)
    ⟨a.input, a.sp - 72#64, a.sp - 56#64, a.sp - 96#64⟩
  rcases hpost with ⟨hfs, htrace, htp, hbrkStart, horacle, hsymtab, hsigActions⟩
  simp only [wp_norm] at hfs htrace htp hbrkStart horacle hsymtab hsigActions
  have hcases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨
      tag = 5 ∨ tag = 6 ∨ tag = 7 ∨ tag = 8 ∨ tag = 9 := by omega
  have htable := append_table_length
  rcases hcases with he | he | he | he | he | he | he | he | he | he
  all_goals
    subst tag
    unfold appendWrapperErrorCode MallocngProcPreserved
    wp_steps
    repeat' (wp_step; wp_steps)
    try (wp_step; wp_steps)
    rw [memRegion_split_sub a.sp 208 112 96,
      memRegion_split_sub a.sp 96 24 72,
      memRegion_split_sub a.sp 72 16 56,
      memRegion_split_sub a.sp 56 24 32,
      memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done

/-- The wrapper's full execution certificate retains permission and process
accounting, rather than trying to recover them from abstract intermediate
memories in the instruction-level spatial proof. -/
def appendHeaderWrapperProcessSpec [RlpTierCHeapPlaced] (bytes : List UInt8)
    (data : BitVec 64) (capacity length tag : Nat) (consumed : Nat := 0) : Spec CallMemory where
  pre := (appendHeaderWrapperSpec bytes data capacity length tag consumed).pre
  post := fun m s0 sf =>
    ⌜ProofLib.NonSyscallPreserved s0 sf⌝ ∗
      (appendHeaderWrapperSpec bytes data capacity length tag consumed).post m s0 sf

/-- Actual wrapper BL, table dispatch, stores and RET, with whole-execution
permission preservation needed to reissue the unchanged allocator frame. -/
theorem appendHeader_wrapper [RlpTierCHeapPlaced] (bytes : List UInt8)
    (data : BitVec 64) (capacity length tag : Nat) (ht : tag ≤ 9)
    (hcore : subroutine_ok (tchPurePC0.rebase tchPl0.base (fun _ => none)) tchPl0.base
      (appendCoreHeaderSpec bytes tag)) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (appendHeaderWrapperProcessSpec bytes data capacity length tag)) := by
  dsimp only
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp hcl
  simp only [Program.fnAddr_rebase, tchPC11_fnOff_0x0, BitVec.add_zero] at hpc
  have hpure := appendHeader_wrapper_pure bytes data capacity length tag ht hcore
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
