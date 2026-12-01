module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesPrefix
public import CaseStudies.AlloyRlp.Proofs.HeapBytesPureConvert
public import CaseStudies.AlloyRlp.Proofs.HeapBytesMemcpy
public import CaseStudies.AlloyRlp.Proofs.HeapBytesEmpty
public import CaseStudies.AlloyRlp.Proofs.HeapBytesPureLift
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Return

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 16000000
set_option Elab.async false

/-- Process fields needed from intermediate memory-operation contracts. Oracle
and symbol-table equality are recovered from whole-execution lifting. -/
def heapBytesTailProc (s0 sf : State) : Prop :=
  sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.tpidrEl0 = s0.tpidrEl0 ∧
    sf.brkStart = s0.brkStart ∧ sf.sigActions = s0.sigActions

/-- Successful nonempty return after the actual read-only copy and both Bytes
conversions. The allocation token and allocator post-environment stay framed. -/
theorem heapBytes_pure_tail [RlpHeapPlaced] (entry s0 : State)
    (out cursor data : BitVec 64) (payload : List UInt8) (total suffix : Nat)
    (hn : payload ≠ []) (hlen : payload.length < 2^63)
    (hcount : suffix ≤ total) (hdata : data ≠ 0#64) (heven : data.getLsbD 0 = false)
    (hpc : s0.pc = heapPl9.base + 72#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hentrysp : entry.sp = s0.sp + 128#64)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = data) (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 payload.length)
    (hx21 : s0.readReg64 .x21 = cursor)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 suffix)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 total)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPurePC9.rebase heapPl9.base (fun _ => none)) (entry.readReg64 .lr) s0
      (inputBytes cursor payload ∗ memRegion data payload.length ∗ memRegion out 40 ∗
        memRegion s0.sp 64 ∗ heapBytesSavedRegs s0.sp entry ∗
        memRegion (s0.sp - 48#64) 48 ∗ heapLibraryData heapMpl)
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧ sf.sp = entry.sp ∧
        CalleeSavedPreserved entry sf ∧ heapBytesTailProc s0 sf)
        (inputBytes cursor payload ∗ pointsToBytes data (payload.map UInt8.toBitVec) ∗
          pointsToBytes out ((heapRecord data.toNat payload.length
            ⟨payload, payload.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
          memRegion (s0.sp - 48#64) 176 ∗ heapLibraryData heapMpl)) := by
  have hpos : 0 < payload.length := by
    cases payload with
    | nil => exact False.elim (hn rfl)
    | cons _ _ => exact Nat.zero_lt_succ _
  have hnz : BitVec.ofNat 64 payload.length ≠ 0#64 := by bv_arith
  have hnotmax : BitVec.ofNat 64 payload.length ≠ 18446744073709551615#64 := by bv_arith
  have hconsumed : BitVec.ofNat 64 total - BitVec.ofNat 64 suffix =
      BitVec.ofNat 64 (total - suffix) := by bv_arith
  unfold inputBytes heapBytesSavedRegs
  wp_conv_pre =>
    rw [heapBytes_data]
    unfold heapBytesVtable
    rw [memRegion_split s0.sp 8 56 (by decide),
      memRegion_split (s0.sp + 8#64) 32 24 (by decide),
      memRegion_split (s0.sp + 8#64 + 32#64) 8 16 (by decide),
      memRegion_split (s0.sp + 8#64 + 32#64 + 8#64) 8 8 (by decide),
      memRegion_split out 8 32 (by decide), memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl39.base) hcl
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl38.base) hcl
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_memcpy
  have hcopylen : (payload.map UInt8.toBitVec).length = payload.length := List.length_map _
  wp_conv_pre => rw [← hcopylen]
  wp_call heapBytes_memcpyRO_pure_cross (data, cursor, payload.map UInt8.toBitVec)
  simp only [ProofLib.StdStartup.StdStatePreserved, wp_norm] at hpost
  rcases hpost with ⟨hfs, htrace, htp, hsig, hbrk, hstart, hphys, hperm⟩
  wp_steps
  repeat' (wp_step; wp_steps)
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_from
  have hcross38 := MultiPlacedLib.subroutine_ok_of_block_hooks (j := 38) (by decide)
    (heapBytes_pure_fromExactVec (s0.sp + 40#64) (s0.sp + 8#64) data (BitVec.ofNat 64 payload.length))
    (P := heapPurePC9.rebase heapPl9.base (fun _ => none))
    (by
      intro pc
      rw [MultiPlacedLib.externAt?_blockProgram_none]
      change none = ((heapPC9.rebase heapPl9.base (fun _ => none)).withSvc noSyscalls).externAt? pc
      rw [externAt?_withSvc]
      exact (PlacedLib.externAt?_program_rebase_none _ _ _ _).symm)
  simp only [heapBytesVecFromSym] at hcross38
  wp_call hcross38 ()
  simp only [MallocngProcPreserved, wp_norm] at hpost
  rcases hpost with ⟨hfs2, htrace2, htp2, hstart2, horacle2, hsym2, hsig2⟩
  wp_steps
  repeat' (wp_step; wp_steps)
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_into
  have hcross39 := MultiPlacedLib.subroutine_ok_of_block_hooks (j := 39) (by decide)
    (heapBytes_pure_intoExactVec (s0.sp + 8#64) (s0.sp + 40#64)
      (heapMpl.ρ heapBytesEvenTableSym) data (BitVec.ofNat 64 payload.length))
    (P := heapPurePC9.rebase heapPl9.base (fun _ => none))
    (by
      intro pc
      rw [MultiPlacedLib.externAt?_blockProgram_none]
      change none = ((heapPC9.rebase heapPl9.base (fun _ => none)).withSvc noSyscalls).externAt? pc
      rw [externAt?_withSvc]
      exact (PlacedLib.externAt?_program_rebase_none _ _ _ _).symm)
  wp_call hcross39 ()
  simp only [MallocngProcPreserved, wp_norm] at hpost
  rcases hpost with ⟨hfs3, htrace3, htp3, hstart3, horacle3, hsym3, hsig3⟩
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold sepPost heapBytesTailProc
  rw [heap_record_success, heapBytes_data]
  unfold heapBytesVtable
  have hspbase : s0.sp = entry.sp - 128#64 := by rw [hentrysp]; bv_lin
  rw [hspbase]
  have hstackbase : entry.sp - 128#64 - 48#64 = entry.sp - 176#64 := by bv_lin
  rw [hstackbase, memRegion_split_sub entry.sp 176 48 128,
    memRegion_split_sub entry.sp 128 8 120,
    memRegion_split_sub entry.sp 120 8 112,
    memRegion_split_sub entry.sp 112 8 104,
    memRegion_split_sub entry.sp 104 8 96,
    memRegion_split_sub entry.sp 96 8 88,
    memRegion_split_sub entry.sp 88 8 80,
    memRegion_split_sub entry.sp 80 8 72,
    memRegion_split_sub entry.sp 72 8 64,
    memRegion_split_sub entry.sp 64 8 56,
    memRegion_split_sub entry.sp 56 8 48,
    memRegion_split_sub entry.sp 48 8 40,
    memRegion_split_sub entry.sp 40 8 32,
    memRegion_split_sub entry.sp 32 8 24,
    memRegion_split_sub entry.sp 24 8 16,
    memRegion_split_sub entry.sp 16 8 8]
  clear hspbase hstackbase
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  constructor
  · simp_all only [wp_norm, arm64_norm, CalleeSavedPreserved]
  · simp_all only [wp_norm, arm64_norm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
