module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanComplete
public import CaseStudies.AlloyRlp.Proofs.HeaderRawReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- An eight-byte maximum header field cannot encode a value outside usize. -/
theorem raw_header_not_too_big (bytes : List UInt8) :
    decodeHeader bytes ≠ .error .inputTooBig := by
  intro he
  cases bytes with
  | nil => simp [decodeHeader] at he
  | cons first tail =>
    have hu : first.toNat < 256 := first.toBitVec.isLt
    simp only [decodeHeader] at he
    repeat' split at he
    all_goals try contradiction
    all_goals try (unfold explicitHeader at he; split at he <;> contradiction)
    all_goals
      have hw : (tail.take (first.toNat - (if 248 ≤ first.toNat then 247 else 183))).length ≤ 8 := by
        simp only [List.length_take]
        split <;> omega
      have hb := bigEndian_fits _ hw
      split at hb <;> simp_all <;> omega

theorem raw_spans_not_too_big (fuel offset : Nat) (bytes : List UInt8) :
    rawItemSpans fuel offset bytes ≠ .error (.header .inputTooBig) := by
  induction fuel generalizing offset bytes with
  | zero => cases bytes <;> simp [rawItemSpans]
  | succ fuel ih =>
    cases bytes with
    | nil => simp [rawItemSpans]
    | cons first tail =>
      intro he
      cases hd : decodeHeader (first :: tail) with
      | error e =>
        have heq : e = .inputTooBig := by
          simpa [rawItemSpans, hd, Except.mapError, Except.bind, Bind.bind] using he
        subst e
        exact raw_header_not_too_big _ hd
      | ok result =>
        rcases result with ⟨header, off⟩
        cases ht : rawItemSpans fuel (offset + (off + header.payloadLength))
            ((first :: tail).drop (off + header.payloadLength)) with
        | error e =>
          have heq : e = .header .inputTooBig := by
            simpa [rawItemSpans, hd, ht, Except.mapError, Except.bind, Bind.bind] using he
          subst e
          exact ih _ _ ht
        | ok spans => simp [rawItemSpans, hd, ht, Except.mapError, Except.bind, Bind.bind] at he

/-- Every reachable first-pass error entry clears exactly the reviewed record
fields and sets the correct return code before the shared record stores. -/
theorem raw_error_prepare [RlpRawPlaced] (s0 : State) (e : RlpError)
    (he : e ≠ .inputTooBig)
    (hpc : s0.pc = rawPl16.base + rawScanErrorPC e) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 352#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x2 = s0.readReg64 .x2 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 e.code ∧ sf.readReg64 .x9 = 0#64 ∧
        sf.readReg64 .x10 = 0#64 ∧ sf.readReg64 .x11 = 0#64 ∧
        sf.readReg64 .x20 = 0#64 ∧ sf.readReg64 .x21 = 0#64 ∧ sf.readReg64 .x22 = 0#64 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf) emp) := by
  cases e with
  | inputTooBig => contradiction
  | inputTooShort =>
    simp only [rawScanErrorPC] at hpc
    iterate 7 wp_step
    unfold MallocngProcPreserved
    wp_done
  | nonCanonicalSingleByte =>
    simp only [rawScanErrorPC] at hpc
    iterate 8 wp_step
    unfold MallocngProcPreserved
    wp_done
  | leadingZero =>
    simp only [rawScanErrorPC] at hpc
    iterate 8 wp_step
    unfold MallocngProcPreserved
    wp_done
  | nonCanonicalSize =>
    simp only [rawScanErrorPC] at hpc
    iterate 8 wp_step
    unfold MallocngProcPreserved
    wp_done

/-- Actual first-pass error preparation and shared epilogue, through RET. -/
theorem raw_error_return [RlpRawPlaced] (entry s0 : State) (out : BitVec 64)
    (e : RlpError) (he : e ≠ .inputTooBig)
    (hx2 : s0.readReg64 .x2 = out)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base + rawScanErrorPC e) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 56 ∗ memRegion s0.sp 560 ∗ rawSavedRegs (s0.sp + 560#64) entry)
      (sepPost (fun sf => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧
        sf.sp = s0.sp + 656#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (pointsToBytes out ((rawRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗ memRegion s0.sp 656)) := by
  refine SepWP.bind_sepPost (raw_error_prepare s0 e he hpc hrun)
    (F := memRegion out 56 ∗ memRegion s0.sp 560 ∗ rawSavedRegs (s0.sp + 560#64) entry)
    (by sep_entail) ?_
  intro sm hpcm hrunm ⟨hspm, h2m, h8m, h9m, h10m, h11m, h20m, h21m, h22m, hvm, hproc⟩
  refine SepWP.done_sepPost
    (raw_return entry sm out 0#64 0 { error := e.code }
      (by cases e <;> decide) (h2m.trans hx2) h8m h9m h10m h11m h20m h21m h22m
      (hvm.trans hv) (by simpa only [hspm] using hsp) hpcm hrunm)
    (F := emp) (by rw [hspm]; sep_entail) ?_ (by rw [hspm]; sep_entail)
  intro sf _ _ ⟨h0f, hspf, hcs, hprocf⟩
  refine ⟨h0f, by simpa only [hspm] using hspf, hcs, ?_⟩
  unfold MallocngProcPreserved at *
  simp_all

end CaseStudies.AlloyRlp.Proofs.Raw
