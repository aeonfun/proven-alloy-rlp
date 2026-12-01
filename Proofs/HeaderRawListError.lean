module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawErrorReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Complete actual execution of every malformed nonempty outer list, through
RET with all caller registers, borrowed bytes and stack ownership restored. -/
theorem raw_list_error_pure [RlpRawPlaced] (s0 : State) (bytes : List UInt8)
    (out : BitVec 64) (header : Header) (off : Nat) (e : RlpError)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hn : 0 < header.payloadLength)
    (hs : rawItemSpans header.payloadLength off
      ((bytes.drop off).take header.payloadLength) = .error (.header e))
    (hb : bytes.length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes (s0.readReg64 .x0) bytes ∗ memRegion out 56 ∗ memRegion (s0.sp - 656#64) 656)
      (sepPost (fun sf => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes (s0.readReg64 .x0) bytes ∗
          pointsToBytes out ((rawRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
          memRegion (s0.sp - 656#64) 656)) := by
  have hnot : e ≠ .inputTooBig := by
    intro hz; subst e
    exact raw_spans_not_too_big _ _ _ hs
  refine SepWP.bind_sepPost (raw_list_scan_error s0 bytes header off e ho hl hn hs hb hx1 hsp hpc hrun)
    (F := memRegion out 56) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  have hspm : sm.sp = s0.sp - 656#64 := hm.1
  have h2m : sm.readReg64 .x2 = out := by unfold rawOuterRegs at hm; simp_all
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs s0 := by unfold rawOuterRegs at hm; simp_all
  have hspalign : (sm.sp &&& 15#64 == 0#64) = true := by rw [hspm]; bv_bits
  have hcacheptr : s0.sp - 656#64 + 16#64 = s0.sp - 640#64 := by bv_arith
  have htailptr : s0.sp - 640#64 + 512#64 = s0.sp - 128#64 := by bv_arith
  have hsaveptr : sm.sp + 560#64 = s0.sp - 96#64 := by rw [hspm]; bv_arith
  refine SepWP.done_sepPost (raw_error_return s0 sm out e hnot h2m hvm hspalign hpcm hrunm)
    (F := inputBytes (s0.readReg64 .x0) bytes) ?_ ?_ ?_
  · rw [hsaveptr, hspm]
    simp only [rawScanCacheTail, Nat.reduceLT, ↓reduceIte, Nat.sub_zero,
      Nat.mul_zero, BitVec.add_zero, Nat.reduceMul]
    rw [memRegion_split (s0.sp - 656#64) 16 544 (by decide), hcacheptr,
      memRegion_split (s0.sp - 640#64) 512 32 (by decide), htailptr]
    sep_entail
  · intro sf _ _ ⟨h0f, hspf, hcs, hprocf⟩
    refine ⟨h0f, ?_, hcs, ?_⟩
    · rw [hspf, hspm]; bv_arith
    · unfold rawOuterRegs MallocngProcPreserved at *
      simp_all
  · rw [hspm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
