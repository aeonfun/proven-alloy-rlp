module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete real list-header encoding, including every long width and the
stock memcpy of the length bytes. Exact capacity fit follows internally from
the output allocation size; all pending copy/cleanup state is preserved. -/
theorem tierCVecU64_encode_header [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (payload capacity : Nat)
    (hb : payload < 2^64) (hcap : capacity < 2^64)
    (hfit : headerLength ⟨true, payload⟩ ≤ capacity)
    (hpc : s0.pc = nestedPl14.base + 304#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 48#64)
    (hx0 : s0.readReg64 .x0 = data) (hx8 : s0.readReg64 .x8 = 0#64)
    (hx9 : s0.readReg64 .x9 = BitVec.ofNat 64 payload)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedPl14.base + 624#64) s0
      (memRegion data (headerLength ⟨true, payload⟩) ∗ memRegion (s0.sp + 40#64) 8 ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
        ((s0.sp + 32#64) ↦₆₄ 0#64))
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩) ∧
        sf.readReg64 .x25 = 128#64 ∧ sf.readReg64 .x26 = 8#64 ∧
        sf.readReg64 .x27 = s0.sp + 40#64 ∧ sf.readReg64 .x28 = s0.readReg64 .x20 ∧
        wordEncodeHeaderStable s0 sf)
        (pointsToBytes data ((encodeHeader ⟨true, payload⟩).map UInt8.toBitVec) ∗
          memRegion (s0.sp + 40#64) 8 ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
          ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (headerLength ⟨true, payload⟩)))) := by
  by_cases hs : payload < 56
  · have h := SepWP.lift_noSyscalls
      (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (pure_tierCVecU64_encode_header_short s0 data payload hs hpc hrun hsp hfp hx0 hx8 hx9)
    have h' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
          sf.readReg64 .x22 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩) ∧
          sf.readReg64 .x25 = 128#64 ∧ sf.readReg64 .x26 = 8#64 ∧
          sf.readReg64 .x27 = s0.sp + 40#64 ∧ sf.readReg64 .x28 = s0.readReg64 .x20 ∧
          wordEncodeHeaderStable s0 sf)
          (pointsToBytes data ((encodeHeader ⟨true, payload⟩).map UInt8.toBitVec) ∗
            ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (headerLength ⟨true, payload⟩)))) :=
      SepWP.mono h (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    exact SepWP.done_sepPost h' (F := memRegion (s0.sp + 40#64) 8 ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data))
      (by sep_entail) (fun _ _ _ hp => hp) (by sep_entail)
  · let k := 7 - payload.log2 / 8
    have hv : (BitVec.ofNat 64 payload).toNat = payload := by bv_arith
    have hlog : payload.log2 < 64 := (Nat.log2_lt (by omega)).2 hb
    have hk : k ≤ 7 := by dsimp only [k]; omega
    have hwidth : payload.log2 / 8 + 1 = 8 - k := by dsimp only [k]; omega
    have hlen : headerLength ⟨true, payload⟩ = 1 + (8 - k) := by
      rw [headerLength_long true payload (by omega)]; omega
    have hsrclen : (unpack64 (rev64 (BitVec.ofNat 64 payload))).length = 8 := rfl
    have hdl : ((unpack64 (rev64 (BitVec.ofNat 64 payload))).drop k).length = 8 - k := by
      rw [List.length_drop, hsrclen]
    have hpref := SepWP.lift_noSyscalls
      (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (pure_tierCVecU64_encode_header_wide_request s0 data payload capacity (by omega)
        hb hcap hfit hpc hrun hsp hfp hx0 hx8 hx9)
    have hpref' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
          sf.readReg64 .x0 = data + 1#64 ∧
          sf.readReg64 .x1 = s0.sp + 40#64 + BitVec.ofNat 64 k ∧
          sf.readReg64 .x2 = BitVec.ofNat 64 (8 - k) ∧
          sf.readReg64 .lr = nestedPl14.base + 572#64 ∧
          sf.readReg64 .x21 = BitVec.ofNat 64 (8 - k) ∧ sf.readReg64 .x25 = 1#64 ∧
          wordEncodeHeaderStable s0 sf)
          ((data ↦₈ (247#8 + BitVec.ofNat 8 (8 - k))) ∗
            ((s0.sp + 40#64) ↦₆₄ rev64 (BitVec.ofNat 64 payload)) ∗
            ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
            ((s0.sp + 32#64) ↦₆₄ 1#64))) :=
      SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 19) hcl
    refine SepWP.bind_sepPost hpref' (F := memRegion (data + 1#64) (8 - k)) ?_ ?_
    · rw [hlen, memRegion_split data 1 (8 - k) (by omega)]
      sep_entail
    · intro sm hpcm hrunm hm
      rcases hm with ⟨hvm, h0m, h1m, h2m, hlrm, h21m, h25m, hstablem⟩
      apply SepWP.done hpcm hrunm
      intro hclm
      have hcopy := tierCHeap_memcpy_call
        (nestedPC14.rebase nestedPl14.base (fun _ => none))
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
        sm (data + 1#64) (s0.sp + 40#64 + BitVec.ofNat 64 k)
        ((unpack64 (rev64 (BitVec.ofNat 64 payload))).drop k) (by rw [hdl]; omega)
        hpcm hrunm (by simpa only [State.spAligned, hstablem.1] using hsp) h0m h1m
        (by simpa only [hdl] using h2m) hclm
      rw [hlrm] at hcopy
      have hsource := pointsToBytes_take_drop (s0.sp + 40#64) k
        (unpack64 (rev64 (BitVec.ofNat 64 payload))) (by rw [hsrclen]; omega)
      wp_conv_pre => rw [pointsTo64_eq_pointsToBytes (s0.sp + 40#64)
        (rev64 (BitVec.ofNat 64 payload)), hsource]
      refine SepWP.bind_sepPost hcopy
        (F := (data ↦₈ (247#8 + BitVec.ofNat 8 (8 - k))) ∗
          pointsToBytes (s0.sp + 40#64) ((unpack64 (rev64 (BitVec.ofNat 64 payload))).take k) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
          ((s0.sp + 32#64) ↦₆₄ 1#64)) ?_ ?_
      · rw [hdl]; sep_entail
      · intro sn hpcn hrunn hn
        rcases hn with ⟨hvn, _, hspn, hcsn, _, hprocn⟩
        have hstablen : wordEncodeHeaderStable s0 sn := by
          unfold wordEncodeHeaderStable CalleeSavedPreserved MallocngProcPreserved at *
          simp_all
        have h21n : sn.readReg64 .x21 = BitVec.ofNat 64 (8 - k) := hcsn.2.2.1.trans h21m
        have h25n : sn.readReg64 .x25 = 1#64 := by unfold CalleeSavedPreserved at hcsn; simp_all
        have hfpn : sn.readReg64 .fp = sn.sp + 48#64 := by
          rw [hstablen.1, hstablen.2.1, hfp]
        have htail := SepWP.lift_noSyscalls
          (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
          (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
          (pure_tierCVecU64_encode_header_wide_finish sn (8 - k) hpcn hrunn
            (by simpa only [State.spAligned, hstablen.1] using hsp) hfpn h21n h25n)
        have htail' : SepWP _ _ _ _
            (sepPost (fun sf => ProofLib.NonSyscallPreserved sn sf ∧
              sf.readReg64 .x22 = BitVec.ofNat 64 (1 + (8 - k)) ∧
              sf.readReg64 .x25 = 128#64 ∧ sf.readReg64 .x26 = 8#64 ∧
              sf.readReg64 .x27 = sn.sp + 40#64 ∧ sf.readReg64 .x28 = sn.readReg64 .x20 ∧
              wordEncodeHeaderStable sn sf)
              ((sn.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (1 + (8 - k)))) :=
          SepWP.mono htail (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
        refine SepWP.done_sepPost htail'
          (F := (data ↦₈ (247#8 + BitVec.ofNat 8 (8 - k))) ∗
            pointsToBytes (data + 1#64) ((unpack64 (rev64 (BitVec.ofNat 64 payload))).drop k) ∗
            pointsToBytes (s0.sp + 40#64 + BitVec.ofNat 64 k)
              ((unpack64 (rev64 (BitVec.ofNat 64 payload))).drop k) ∗
            pointsToBytes (s0.sp + 40#64) ((unpack64 (rev64 (BitVec.ofNat 64 payload))).take k) ∗
            ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data))
          (by rw [hstablen.1]; sep_entail) ?_ ?_
        · intro sf _ _ hf
          rcases hf with ⟨hvf, h22f, h25f, h26f, h27f, h28f, hstablef⟩
          exact ⟨hvm.trans (hvn.trans hvf), by simpa only [hlen] using h22f, h25f, h26f,
            by simpa only [hstablen.1] using h27f,
            h28f.trans hstablen.2.2.2.1, wordEncodeHeaderStable_trans hstablen hstablef⟩
        · have hout : pointsToBytes data ((encodeHeader ⟨true, payload⟩).map UInt8.toBitVec) =
              (data ↦₈ (247#8 + BitVec.ofNat 8 (8 - k))) ∗
                pointsToBytes (data + 1#64) ((unpack64 (rev64 (BitVec.ofNat 64 payload))).drop k) := by
            have hm := encodeHeader_long_bytes true (BitVec.ofNat 64 payload) (by omega)
            simp only [hv, hwidth, ↓reduceIte] at hm
            rw [hm, pointsToBytes_cons]
            congr 2
            bv_arith
          have hscratch : pointsToBytes (s0.sp + 40#64) ((unpack64 (rev64 (BitVec.ofNat 64 payload))).take k) ∗
              pointsToBytes (s0.sp + 40#64 + BitVec.ofNat 64 k)
                ((unpack64 (rev64 (BitVec.ofNat 64 payload))).drop k) ⊢ memRegion (s0.sp + 40#64) 8 := by
            rw [← hsource]
            exact pointsToBytes_entails_memRegion _ _
          rw [hstablen.1, hlen, hout]
          refine Entails.trans ?_ (Entails.trans (sepConj_mono_right
            (P := ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (1 + (8 - k))) ∗
              (data ↦₈ (247#8 + BitVec.ofNat 8 (8 - k))) ∗
              pointsToBytes (data + 1#64) ((unpack64 (rev64 (BitVec.ofNat 64 payload))).drop k) ∗
              ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data)) hscratch)
            (by sep_entail))
          sep_entail

end CaseStudies.AlloyRlp.Proofs
