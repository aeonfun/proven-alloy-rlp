module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendEmptyList
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem appendEmptyCore_cross [RlpTierCHeapPlaced] (tail : List UInt8) :
    subroutine_ok (tchPurePC11.rebase tchPl11.base (fun _ => none)) tchPl0.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl (appendCoreEmptyListSpec tail)) := by
  have hc := appendCore_emptyList_precise_pure tail
  dsimp only at hc
  simp only [Program.fnAddr_rebase, tchPurePC0_fnOff_0x0, BitVec.add_zero] at hc
  have hcl : subroutine_ok
      (alloyRlpTierCHeapMultiLib.blockProgram tchMpl 0 (fun _ => none) (fun _ => none) noSyscalls)
      tchPl0.base (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl (appendCoreEmptyListSpec tail)) := by
    change subroutine_ok (tchPurePC0.rebase tchPl0.base (fun _ => none)) tchPl0.base _
    exact subroutine_ok_mono_entails hc (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block_hooks (by decide) hcl
    (by intro pc; rw [MultiPlacedLib.externAt?_blockProgram_none]
        change none = (tchPurePC11.rebase tchPl11.base (fun _ => none)).externAt? pc
        exact (PlacedLib.externAt?_program_rebase_none _ _ _ _).symm) rfl

/-- Empty-list success executes the actual core call, success table arm,
consumed-byte subtraction, record stores and RET. -/
theorem appendEmptyWrapper_pure [RlpTierCHeapPlaced] (tail : List UInt8)
    (data : BitVec 64) (capacity length : Nat) :
    let prog := tchPurePC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (appendHeaderWrapperSpec (192 :: tail) data capacity length (2^64 - 1) 1)) := by
  dsimp only
  wp_entry
  have hfloor : 208 ≤ a.sp.toNat := by assumption
  have hcalleeStack : 112 ≤ (a.sp - 96#64).toNat := by bv_arith
  have hb : (192 :: tail : List UInt8).length < 2^64 := by assumption
  have hconsumed : BitVec.ofNat 64 (192 :: tail : List UInt8).length -
      BitVec.ofNat 64 tail.length = 1#64 := by simp only [List.length_cons] at *; bv_arith
  have herr : appendWrapperErrorCode (2^64 - 1) = 0 := by decide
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
  wp_call (appendEmptyCore_cross tail)
    ⟨a.input, a.sp - 72#64, a.sp - 56#64, a.sp - 96#64⟩
  rcases hpost with ⟨hfs, htrace, htp, hbrkStart, horacle, hsymtab, hsigActions⟩
  simp only [wp_norm] at hfs htrace htp hbrkStart horacle hsymtab hsigActions
  have htable := append_table_length
  simp only [herr]
  unfold MallocngProcPreserved
  wp_steps
  repeat' (wp_step; wp_steps)
  rw [memRegion_split_sub a.sp 208 112 96,
    memRegion_split_sub a.sp 96 24 72,
    memRegion_split_sub a.sp 72 8 64,
    memRegion_split_sub a.sp 64 8 56,
    memRegion_split_sub a.sp 56 24 32,
    memRegion_split_sub a.sp 32 8 24,
    memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  wp_done

theorem appendEmptyWrapper [RlpTierCHeapPlaced] (tail : List UInt8)
    (data : BitVec 64) (capacity length : Nat) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (appendHeaderWrapperProcessSpec (192 :: tail) data capacity length (2^64 - 1) 1)) := by
  dsimp only
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp hcl
  simp only [Program.fnAddr_rebase, tchPC11_fnOff_0x0, BitVec.add_zero] at hpc
  have hpure := appendEmptyWrapper_pure tail data capacity length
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

/-- Complete empty-list success against every clause of the unchanged
reviewed append contract, preserving any reserved or nonempty entry vector. -/
theorem append_emptyList_placed [RlpTierCHeapPlaced] (h : HeapContext) (tail : List UInt8)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h (192 :: tail) old data capacity oldConsumed oldError)) := by
  apply append_unchanged_contract h (192 :: tail) old data capacity oldConsumed oldError (2^64 - 1) 1
  · have herr : appendWrapperErrorCode (2^64 - 1) = 0 := by decide
    simpa only [herr] using decodeAppendU64_empty_list (old.map BitVec.toNat) tail
  · exact appendEmptyWrapper tail data capacity old.length

end CaseStudies.AlloyRlp.Proofs
