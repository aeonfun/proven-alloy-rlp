module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSecondAdvance

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Complete second-pass iteration, with the pre-counted capacity used to
exclude growth at the real guard after re-validating the immediate header. -/
theorem raw_second_item [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (header : Header) (off written capacity : Nat)
    (ho : decodeHeader (first :: tail) = .ok (header, off))
    (hb : (first :: tail).length < 2^64) (hcap : capacity < 2^64) (hroom : written < capacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 (first :: tail).length)
    (hx15 : s0.readReg64 .x15 = 4294967223#64)
    (hx16 : s0.readReg64 .x16 = 4294967287#64)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 written)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + (if (first :: tail).length = off + header.payloadLength then 1696#64 else 1248#64))
      s0 (inputBytes (s0.readReg64 .x19) (first :: tail) ∗
        rawSecondLocals (s0.readReg64 .x29) capacity written ∗
        memRegion (s0.readReg64 .x8 + BitVec.ofNat 64 (16 * written)) 16)
      (sepPost (fun sf => rawSecondCallerStable s0 sf ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 ((first :: tail).length - (off + header.payloadLength)) ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 + BitVec.ofNat 64 (off + header.payloadLength) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (written + 1))
        (inputBytes (s0.readReg64 .x19) (first :: tail) ∗
          rawSecondLocals (s0.readReg64 .x29) capacity (written + 1) ∗
          ((s0.readReg64 .x8 + BitVec.ofNat 64 (16 * written)) ↦₆₄ s0.readReg64 .x19) ∗
          ((s0.readReg64 .x8 + BitVec.ofNat 64 (16 * written) + 8#64) ↦₆₄
            BitVec.ofNat 64 (off + header.payloadLength)))) := by
  have hheader : SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: tail))
      (sepPost (fun sf => rawSecondHeaderStable s0 sf ∧
        sf.readReg64 .x9 = BitVec.ofNat 64 ((first :: tail).length - off) ∧
        sf.readReg64 .x25 = s0.readReg64 .x19 + BitVec.ofNat 64 off ∧
        sf.readReg64 .x28 = BitVec.ofNat 64 header.payloadLength)
        (inputBytes (s0.readReg64 .x19) (first :: tail))) := by
    refine SepWP.mono (raw_second_header s0 first tail header off ho hb hx24 hx15 hx16 hpc hrun) ?_
    intro sf Q _ _ ⟨hs, h9, h25, h28, hQ⟩
    exact ⟨⟨hs, h9, h25, h28⟩, hQ⟩
  refine SepWP.bind_sepPost hheader
    (F := rawSecondLocals (s0.readReg64 .x29) capacity written ∗
      memRegion (s0.readReg64 .x8 + BitVec.ofNat 64 (16 * written)) 16)
    (by sep_entail) ?_
  intro sm hpcm hrunm ⟨hs, h9, h25, h28⟩
  have hs24 : sm.readReg64 .x24 = s0.readReg64 .x24 := by unfold rawSecondHeaderStable at hs; simp_all
  have hs19 : sm.readReg64 .x19 = s0.readReg64 .x19 := by unfold rawSecondHeaderStable at hs; simp_all
  have hs22 : sm.readReg64 .x22 = s0.readReg64 .x22 := by unfold rawSecondHeaderStable at hs; simp_all
  have hs8 : sm.readReg64 .x8 = s0.readReg64 .x8 := by unfold rawSecondHeaderStable at hs; simp_all
  have hs29 : sm.readReg64 .x29 = s0.readReg64 .x29 := by unfold rawSecondHeaderStable at hs; simp_all
  refine SepWP.done_sepPost
    (raw_second_advance sm (first :: tail).length off header.payloadLength written capacity
      hb hcap hroom (decodeHeader_bounds _ _ _ ho) (hs24.trans hx24) h9 h28
      (by simpa only [hs19] using h25) (hs22.trans hx22) hpcm hrunm)
    (F := inputBytes (s0.readReg64 .x19) (first :: tail)) ?_ ?_ ?_
  · simp only [hs29, hs8]; sep_entail
  · intro sf _ _ ⟨hst, h24, h19, h22⟩
    exact ⟨rawSecondCallerStable_trans (rawSecondHeaderStable_caller hs) hst,
      h24, by simpa only [hs19] using h19, h22⟩
  · simp only [hs29, hs8, hs19]; sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
