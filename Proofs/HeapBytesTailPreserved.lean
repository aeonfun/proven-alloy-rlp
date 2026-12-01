module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesTail

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- The complete nonallocating success tail under the real standard handler,
including exact permissions and process preservation for heap recovery. -/
theorem heapBytes_tail_preserved [RlpHeapPlaced] (entry s0 : State)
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
    SepWP (heapPC9.rebase heapPl9.base (fun _ => none)) (entry.readReg64 .lr) s0
      (inputBytes cursor payload ∗ memRegion data payload.length ∗ memRegion out 40 ∗
        memRegion s0.sp 64 ∗ heapBytesSavedRegs s0.sp entry ∗
        memRegion (s0.sp - 48#64) 48 ∗ heapLibraryData heapMpl)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧ sf.sp = entry.sp ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes cursor payload ∗ pointsToBytes data (payload.map UInt8.toBitVec) ∗
          pointsToBytes out ((heapRecord data.toNat payload.length
            ⟨payload, payload.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
          memRegion (s0.sp - 48#64) 176 ∗ heapLibraryData heapMpl) sf Q) := by
  have ht := heapBytes_liftPure
    (prog := heapPC9.rebase heapPl9.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapBytes_pure_tail entry s0 out cursor data payload total suffix hn hlen
      hcount hdata heven hpc hrun hsp hentrysp hcl hx0 hfp hx19 hx20 hx21 hx22 hx23
      hx24 hx25 hx26 hx27 hx28 hv)
  refine SepWP.mono ht ?_
  intro sf Q _ _ hp
  rcases hp with ⟨hnsp, horacle, hsym, ⟨⟨h0, hsp', hcs, hproc⟩, hQ⟩⟩
  rcases hproc with ⟨hfs, htrace, htp, hstart, hsig⟩
  exact ⟨hnsp, ⟨⟨h0, hsp', hcs, hfs, htrace, htp, hstart, horacle, hsym, hsig⟩, hQ⟩⟩

end CaseStudies.AlloyRlp.Proofs
