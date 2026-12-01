module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawEntryAll
public import CaseStudies.AlloyRlp.Proofs.HeaderRawCacheInit
public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanLoopError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

def rawEntryRegs (entry sf : State) (bytes : List UInt8) (off len : Nat) : Prop :=
  sf.sp = entry.sp - 656#64 ∧ sf.readReg64 .x29 = entry.sp - 96#64 ∧
  sf.readReg64 .x0 = entry.readReg64 .x0 ∧ sf.readReg64 .x1 = entry.readReg64 .x1 ∧
  sf.readReg64 .x2 = entry.readReg64 .x2 ∧
  sf.readReg64 .x19 = entry.readReg64 .x0 + BitVec.ofNat 64 off ∧
  sf.readReg64 .x24 = BitVec.ofNat 64 len ∧
  sf.readReg64 .x23 = BitVec.ofNat 64 (bytes.length - (off + len)) ∧
  sf.readReg64 .x20 = entry.readReg64 .x20 ∧ sf.readReg64 .x21 = entry.readReg64 .x21 ∧
  sf.readReg64 .x22 = entry.readReg64 .x22 ∧
  sf.readReg64 .x25 = entry.readReg64 .x25 ∧ sf.readReg64 .x26 = entry.readReg64 .x26 ∧
  sf.readReg64 .x27 = entry.readReg64 .x27 ∧ sf.readReg64 .x28 = entry.readReg64 .x28 ∧
  sf.readReg64 .lr = entry.readReg64 .lr ∧ calleeSavedVRegs sf = calleeSavedVRegs entry ∧
  MallocngProcPreserved entry sf

def rawCacheRegs (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
  sf.readReg64 .x1 = s0.readReg64 .x1 ∧ sf.readReg64 .x2 = s0.readReg64 .x2 ∧
  sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
  sf.readReg64 .x22 = 0#64 ∧ sf.readReg64 .x8 = s0.readReg64 .x24 ∧
  sf.readReg64 .x10 = s0.sp + 16#64 ∧ sf.readReg64 .x13 = s0.readReg64 .x19 ∧
  sf.readReg64 .x11 = 4294967223#64 ∧ sf.readReg64 .x12 = 4294967287#64 ∧
  sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x29 = s0.readReg64 .x29 ∧
  sf.readReg64 .lr = s0.readReg64 .lr ∧
  sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
  sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
  sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
  calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- Caller and outer-list state at either scan cut point. -/
def rawOuterRegs (entry sf : State) (bytes : List UInt8) (off len : Nat) : Prop :=
  sf.sp = entry.sp - 656#64 ∧ sf.readReg64 .x29 = entry.sp - 96#64 ∧
  sf.readReg64 .x0 = entry.readReg64 .x0 ∧ sf.readReg64 .x1 = entry.readReg64 .x1 ∧
  sf.readReg64 .x2 = entry.readReg64 .x2 ∧
  sf.readReg64 .x19 = entry.readReg64 .x0 + BitVec.ofNat 64 off ∧
  sf.readReg64 .x24 = BitVec.ofNat 64 len ∧
  sf.readReg64 .x23 = BitVec.ofNat 64 (bytes.length - (off + len)) ∧
  sf.readReg64 .x20 = entry.readReg64 .x20 ∧ sf.readReg64 .x21 = entry.readReg64 .x21 ∧
  sf.readReg64 .x25 = entry.readReg64 .x25 ∧ sf.readReg64 .x26 = entry.readReg64 .x26 ∧
  sf.readReg64 .x27 = entry.readReg64 .x27 ∧ sf.readReg64 .x28 = entry.readReg64 .x28 ∧
  sf.readReg64 .lr = entry.readReg64 .lr ∧ calleeSavedVRegs sf = calleeSavedVRegs entry ∧
  MallocngProcPreserved entry sf

def rawScanStartRegs (entry sf : State) (bytes : List UInt8) (off len : Nat) : Prop :=
  rawOuterRegs entry sf bytes off len ∧
  sf.readReg64 .x22 = 0#64 ∧ sf.readReg64 .x8 = BitVec.ofNat 64 len ∧
  sf.readReg64 .x10 = entry.sp - 640#64 ∧
  sf.readReg64 .x13 = entry.readReg64 .x0 + BitVec.ofNat 64 off ∧
  sf.readReg64 .x11 = 4294967223#64 ∧ sf.readReg64 .x12 = 4294967287#64

def rawScanStartMemory (entry : State) (bytes : List UInt8) : SepProp :=
  inputBytes (entry.readReg64 .x0) bytes ∗ memRegion (entry.sp - 656#64) 16 ∗
    memRegion (entry.sp - 640#64) 512 ∗ memRegion (entry.sp - 128#64) 32 ∗
    rawSavedRegs (entry.sp - 96#64) entry

/-- Compose every successful nonempty outer-list header and the complete cache
initialization into the real first child-header entry. -/
theorem raw_scan_start [RlpRawPlaced] (s0 : State) (bytes : List UInt8)
    (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hn : 0 < header.payloadLength) (hb : bytes.length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 592#64) s0
      (inputBytes (s0.readReg64 .x0) bytes ∗ memRegion (s0.sp - 656#64) 656)
      (sepPost (fun sf => rawScanStartRegs s0 sf bytes off header.payloadLength)
        (rawScanStartMemory s0 bytes)) := by
  have he : SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 408#64) s0
      (inputBytes (s0.readReg64 .x0) bytes ∗ memRegion (s0.sp - 656#64) 656)
      (sepPost (fun sf => rawEntryRegs s0 sf bytes off header.payloadLength)
        (inputBytes (s0.readReg64 .x0) bytes ∗ memRegion (s0.sp - 656#64) 560 ∗
          rawSavedRegs (s0.sp - 96#64) s0)) := by
    refine SepWP.mono (raw_entry_list s0 bytes header off ho hl hn hb hx1 hsp hpc hrun) ?_
    intro sf Q _ _ hpost
    simpa only [rawEntryPost, rawEntryRegs, sepPost, and_assoc] using hpost
  refine SepWP.bind_sepPost he (F := emp) (by sep_entail) ?_
  intro sm hpcm hrunm hem
  have hspm : sm.sp = s0.sp - 656#64 := hem.1
  have h24m : sm.readReg64 .x24 = BitVec.ofNat 64 header.payloadLength := by
    unfold rawEntryRegs at hem; simp_all
  have hspalign : (sm.sp &&& 15#64 == 0#64) = true := by rw [hspm]; bv_bits
  have hnz : sm.readReg64 .x24 ≠ 0#64 := by
    have hp := decodeHeader_bounds bytes header off ho
    rw [h24m]; bv_arith
  have hcache : SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 592#64) sm (memRegion (sm.sp + 16#64) 512)
      (sepPost (rawCacheRegs sm) (memRegion (sm.sp + 16#64) 512)) := by
    refine SepWP.mono (raw_cache_init sm hpcm hrunm hspalign hnz) ?_
    intro sf Q _ _ hpost
    simpa only [rawCachePost, rawCacheRegs, sepPost, and_assoc] using hpost
  have hcacheptr : sm.sp + 16#64 = s0.sp - 640#64 := by rw [hspm]; bv_arith
  have htailptr : s0.sp - 656#64 + 16#64 + 512#64 = s0.sp - 128#64 := by bv_arith
  refine SepWP.done_sepPost hcache
    (F := inputBytes (s0.readReg64 .x0) bytes ∗ memRegion (s0.sp - 656#64) 16 ∗
      memRegion (s0.sp - 128#64) 32 ∗ rawSavedRegs (s0.sp - 96#64) s0) ?_ ?_ ?_
  · rw [hcacheptr]
    rw [memRegion_split (s0.sp - 656#64) 16 544 (by decide),
      memRegion_split (s0.sp - 656#64 + 16#64) 512 32 (by decide), htailptr]
    have hp : s0.sp - 656#64 + 16#64 = s0.sp - 640#64 := by bv_arith
    rw [hp]
    sep_entail
  · intro sf _ _ hcf
    unfold rawScanStartRegs rawOuterRegs rawEntryRegs rawCacheRegs MallocngProcPreserved at *
    simp_all
  · unfold rawScanStartMemory
    rw [hcacheptr]
    sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
