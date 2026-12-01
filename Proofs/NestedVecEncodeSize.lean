module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodePure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Lift a kernel-checked allocation-free encoder segment to its real standard
handler while retaining exact VM/process preservation in the postcondition. -/
theorem nestedEncode_lift_pure [RlpTierCHeapPlaced] {target : BitVec 64} {s0 : State}
    {P Q : SepProp} {φ : State → Prop}
    (h : SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) target s0 P
      (sepPost φ Q)) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) target s0 P
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧ φ sf) Q) := by
  have hl := SepWP.lift_noSyscalls
    (prog := nestedPC15.rebase nestedPl15.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) h
  exact SepWP.mono hl (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)

/-- Entire actual first nested pass and exact output malloc request after
owned-copy return. Numeric bounds are the already-reviewed size obligations;
this continuation does not assume any allocator outcome. -/
theorem nestedVec_encode_size_nonempty [RlpTierCHeapPlaced] (s0 : State)
    (children : List (List UInt8 × BitVec 64)) (data : BitVec 64)
    (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64)
    (hencoded : headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst) < 2^63)
    (hpc : s0.pc = nestedPl15.base + 52#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let size := headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst)
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (nestedMpl.base 22) s0
      ((((s0.sp + 32#64) ↦₆₄ data) ∗
        ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 children.length)) ∗
        nestedLengthChildren data children)
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 size ∧ sf.readReg64 .x21 = BitVec.ofNat 64 size ∧
        sf.readReg64 .lr = nestedPl15.base + 248#64 ∧ sf.sp = s0.sp ∧
        sf.readReg64 .fp = s0.readReg64 .fp ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x22 = s0.readReg64 .x22 ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 children.length ∧
        sf.readReg64 .x24 = data + BitVec.ofNat 64 (24 * children.length) ∧
        sf.readReg64 .x25 = data ∧ nestedEncodeHighStable s0 sf)
        ((((s0.sp + 32#64) ↦₆₄ data) ∗
          ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 children.length)) ∗
          nestedLengthChildren data children)) := by
  dsimp only
  let payload := nestedListPayloadLength (children.map Prod.fst)
  have hp : payload < 2^64 := by dsimp only [payload]; omega
  have hn : (BitVec.ofNat 64 payload).toNat = payload := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
  have hh := headerLength_bounds true (BitVec.ofNat 64 payload)
  rw [hn] at hh
  have hbegin := nestedEncode_lift_pure
    (pure_nestedVec_encode_length_begin s0 data children.length
      (List.length_pos_iff.mpr hne) (by omega) hpc hrun hsp)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl15.base + 108#64) hcl
  apply SepWP.seq (SepWP.frame_sepPost hbegin (F := nestedLengthChildren data children))
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨⟨hvm, h25m, h8m, h23m, h24m, h9m, h10m, h11m, hstablem⟩, hQ⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hloop := nestedEncode_lift_pure
    (pure_nestedVec_encode_length_loop sm children data 0 hne hb hchildren hpcm hrunm
      h24m h9m h10m h11m h8m)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl15.base + 184#64) hclm
  apply SepWP.seq (SepWP.weaken_pre (Entails.trans hQ (by sep_entail))
    (SepWP.frame_sepPost hloop (F := ((s0.sp + 32#64) ↦₆₄ data) ∗
      ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 children.length))))
  intro sn R hpcn hrunn hn
  rcases hn with ⟨⟨hvn, _, h8n, hstablen⟩, hR⟩
  apply SepWP.done hpcn hrunn
  intro hcln
  have hspn : sn.sp = s0.sp := hstablen.1.trans hstablem.1
  have htail := nestedEncode_lift_pure
    (pure_nestedVec_encode_output_request sn payload hp (by omega) hencoded hpcn hrunn
      (by simpa only [State.spAligned, hspn] using hsp)
      (by simpa only [Nat.zero_add] using h8n) hcln)
  refine SepWP.mono (SepWP.weaken_pre (Entails.trans hR (by sep_entail))
    (SepWP.frame_sepPost htail
      (F := (((s0.sp + 32#64) ↦₆₄ data) ∗
        ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 children.length)) ∗
        nestedLengthChildren data children))) ?_
  intro sf S hpcf hrunf hf
  rcases hf with ⟨⟨hvf, hret⟩, hS⟩
  refine ⟨⟨hvm.trans (hvn.trans hvf), ?_⟩, Entails.trans hS (by sep_entail)⟩
  unfold nestedEncodePassStable nestedEncodeLengthOuterStable heapU64FinishStable
    nestedEncodeHighStable MallocngProcPreserved at *
  simp_all [payload]

end CaseStudies.AlloyRlp.Proofs
