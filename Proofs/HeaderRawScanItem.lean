module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanHeader
public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanAdvance

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- One complete validated child iteration, including the optional stack-cache
write and the actual back edge or counting-pass exit. -/
theorem raw_scan_item [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (header : Header) (off count : Nat)
    (ho : decodeHeader (first :: tail) = .ok (header, off))
    (hb : (first :: tail).length < 2^64) (hc : count + 1 < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 count)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + (if (first :: tail).length = off + header.payloadLength then 900#64 else 592#64))
      s0 (inputBytes (s0.readReg64 .x13) (first :: tail) ∗ rawScanSlot s0 count)
      (sepPost (fun sf => rawScanCallerStable s0 sf ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 ((first :: tail).length - (off + header.payloadLength)) ∧
        sf.readReg64 .x13 = s0.readReg64 .x13 + BitVec.ofNat 64 (off + header.payloadLength) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (count + 1))
        (inputBytes (s0.readReg64 .x13) (first :: tail) ∗
          rawScanSlotPost s0 count (off + header.payloadLength))) := by
  have hheader : SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 836#64) s0 (inputBytes (s0.readReg64 .x13) (first :: tail))
      (sepPost (fun sf => rawScanStable s0 sf ∧
        sf.readReg64 .x9 = BitVec.ofNat 64 ((first :: tail).length - off) ∧
        sf.readReg64 .x15 = s0.readReg64 .x13 + BitVec.ofNat 64 off ∧
        sf.readReg64 .x14 = BitVec.ofNat 64 header.payloadLength)
        (inputBytes (s0.readReg64 .x13) (first :: tail))) := by
    refine SepWP.mono (raw_scan_header s0 first tail header off ho hb hx8 hx11 hx12 hpc hrun) ?_
    intro sf Q _ _ ⟨hs, h9, h15, h14, hQ⟩
    exact ⟨⟨hs, h9, h15, h14⟩, hQ⟩
  refine SepWP.bind_sepPost hheader (F := rawScanSlot s0 count) (Entails.refl _) ?_
  intro sm hpcm hrunm ⟨hs, h9, h15, h14⟩
  have hs8 : sm.readReg64 .x8 = s0.readReg64 .x8 := by unfold rawScanStable at hs; simp_all
  have hs13 : sm.readReg64 .x13 = s0.readReg64 .x13 := by unfold rawScanStable at hs; simp_all
  have hs22 : sm.readReg64 .x22 = s0.readReg64 .x22 := by unfold rawScanStable at hs; simp_all
  have hs10 : sm.readReg64 .x10 = s0.readReg64 .x10 := by unfold rawScanStable at hs; simp_all
  have hssp : sm.sp = s0.sp := hs.1
  have hadv : SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + (if (first :: tail).length = off + header.payloadLength then 900#64 else 592#64))
      sm (rawScanSlot sm count)
      (sepPost (fun sf => rawScanCallerStable sm sf ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 ((first :: tail).length - (off + header.payloadLength)) ∧
        sf.readReg64 .x13 = sm.readReg64 .x13 + BitVec.ofNat 64 (off + header.payloadLength) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (count + 1))
        (rawScanSlotPost sm count (off + header.payloadLength))) := by
    refine SepWP.mono (raw_scan_advance sm (first :: tail).length off header.payloadLength count
      hb hc (decodeHeader_bounds _ _ _ ho) (hs8.trans hx8) h9 h14
      (by simpa only [hs13] using h15) (hs22.trans hx22)
      (by simpa only [hssp] using hsp) hpcm hrunm) ?_
    intro sf Q _ _ ⟨hst, h8, h13, h22, hQ⟩
    exact ⟨⟨hst, h8, h13, h22⟩, hQ⟩
  refine SepWP.done_sepPost hadv
    (F := inputBytes (s0.readReg64 .x13) (first :: tail)) ?_ ?_ ?_
  · simp only [rawScanSlot, hs10]; sep_entail
  · intro sf _ _ ⟨hst, h8, h13, h22⟩
    exact ⟨rawScanCallerStable_trans (rawScanStable_caller hs) hst,
      h8, by simpa only [hs13] using h13, h22⟩
  · simp only [rawScanSlotPost, hs10, hs13]; sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
