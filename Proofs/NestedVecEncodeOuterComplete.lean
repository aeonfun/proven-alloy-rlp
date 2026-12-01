module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeOuterSelect

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete actual enclosing-list header for nonempty outer vectors,
including all long widths, real stock memcpy, saved original copy pointer,
exact initialized output length and item-loop entry. -/
theorem nestedVec_encode_outer_header [RlpTierCHeapPlaced] (s0 : State)
    (data copy : BitVec 64) (payload capacity length : Nat)
    (hb : payload < 2^64) (hcap : capacity < 2^64)
    (hpos : 0 < length) (hcount : length < 2^64)
    (hfit : headerLength ⟨true, payload⟩ ≤ capacity)
    (hpc : s0.pc = nestedPl15.base + 412#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx0 : s0.readReg64 .x0 = data) (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 payload)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 capacity)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 length) (hx25 : s0.readReg64 .x25 = copy)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 624#64) s0
      (memRegion data (headerLength ⟨true, payload⟩) ∗ memRegion (s0.sp + 72#64) 8 ∗
        memRegion (s0.sp + 16#64) 8 ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
        ((s0.sp + 64#64) ↦₆₄ 0#64))
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩) ∧
        sf.readReg64 .x19 = copy ∧ sf.readReg64 .x26 = 1#64 ∧ sf.readReg64 .x27 = 129#64 ∧
        nestedEncodeOuterHeaderStable s0 sf)
        (pointsToBytes data ((encodeHeader ⟨true, payload⟩).map UInt8.toBitVec) ∗
          memRegion (s0.sp + 72#64) 8 ∗ ((s0.sp + 16#64) ↦₆₄ copy) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (headerLength ⟨true, payload⟩)))) := by
  by_cases hs : payload < 56
  · have h := nestedEncode_lift_pure
      (pure_nestedVec_encode_outer_header_short_selected s0 data copy payload capacity length hs hcap
        (by rw [headerLength_short true payload hs] at hfit; omega) hcount
        hpc hrun hsp hfp hx0 hx8 hx21 hx23 hx25)
    simp only [Nat.ne_of_gt hpos, ↓reduceIte] at h
    refine SepWP.done_sepPost h
      (F := memRegion (s0.sp + 72#64) 8 ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data))
      (by sep_entail) ?_ (by sep_entail)
    intro sf _ _ hf
    rcases hf with ⟨hvm, h21f, hc, hstablef⟩
    obtain ⟨h19f, h26f, h27f⟩ := hc (by omega)
    exact ⟨hvm, h21f, h19f, h26f, h27f, hstablef⟩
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
    have hpref := nestedEncode_lift_pure
      (pure_nestedVec_encode_outer_header_wide_request_selected s0 data payload capacity (by omega)
        hb hcap hfit hpc hrun hsp hfp hx0 hx8 hx21)
    apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 19) hcl
    refine SepWP.bind_sepPost hpref
      (F := memRegion (data + 1#64) (8 - k) ∗ memRegion (s0.sp + 16#64) 8) ?_ ?_
    · rw [hlen, memRegion_split data 1 (8 - k) (by omega)]
      sep_entail
    · intro sm hpcm hrunm hm
      rcases hm with ⟨hvm, h0m, h1m, h2m, hlrm, h21m, h22m, hstablem⟩
      apply SepWP.done hpcm hrunm
      intro hclm
      have hspm : sm.sp = s0.sp := hstablem.1
      have hcopy := tierCHeap_memcpy_call
        (nestedPC15.rebase nestedPl15.base (fun _ => none))
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
        sm (data + 1#64) (s0.sp + 72#64 + BitVec.ofNat 64 k)
        ((unpack64 (rev64 (BitVec.ofNat 64 payload))).drop k) (by rw [hdl]; omega)
        hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) h0m h1m
        (by simpa only [hdl] using h2m) hclm
      rw [hlrm] at hcopy
      have hsource := pointsToBytes_take_drop (s0.sp + 72#64) k
        (unpack64 (rev64 (BitVec.ofNat 64 payload))) (by rw [hsrclen]; omega)
      wp_conv_pre => rw [pointsTo64_eq_pointsToBytes (s0.sp + 72#64)
        (rev64 (BitVec.ofNat 64 payload)), hsource]
      refine SepWP.bind_sepPost hcopy
        (F := (data ↦₈ (247#8 + BitVec.ofNat 8 (8 - k))) ∗
          pointsToBytes (s0.sp + 72#64) ((unpack64 (rev64 (BitVec.ofNat 64 payload))).take k) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ 1#64) ∗ memRegion (s0.sp + 16#64) 8) ?_ ?_
      · rw [hdl]; sep_entail
      · intro sn hpcn hrunn hn
        rcases hn with ⟨hvn, _, hspn, hcsn, _, hprocn⟩
        have hstablen : nestedEncodeOuterHeaderStable s0 sn := by
          unfold nestedEncodeOuterHeaderStable CalleeSavedPreserved MallocngProcPreserved at *
          simp_all
        have h21n : sn.readReg64 .x21 = 1#64 := hcsn.2.2.1.trans h21m
        have h22n : sn.readReg64 .x22 = BitVec.ofNat 64 (8 - k) := hcsn.2.2.2.1.trans h22m
        have h23n : sn.readReg64 .x23 = BitVec.ofNat 64 length := hstablen.2.2.1.trans hx23
        have h25n : sn.readReg64 .x25 = copy := hstablen.2.2.2.2.1.trans hx25
        have hfpn : sn.readReg64 .fp = sn.sp + 80#64 := by rw [hstablen.1, hstablen.2.1, hfp]
        have htail := nestedEncode_lift_pure
          (pure_nestedVec_encode_outer_header_wide_finish sn copy (8 - k) length hcount hpcn hrunn
            (by simpa only [State.spAligned, hstablen.1] using hsp) hfpn h21n h22n h23n h25n)
        simp only [Nat.ne_of_gt hpos, ↓reduceIte] at htail
        refine SepWP.done_sepPost htail
          (F := (data ↦₈ (247#8 + BitVec.ofNat 8 (8 - k))) ∗
            pointsToBytes (data + 1#64) ((unpack64 (rev64 (BitVec.ofNat 64 payload))).drop k) ∗
            pointsToBytes (s0.sp + 72#64 + BitVec.ofNat 64 k)
              ((unpack64 (rev64 (BitVec.ofNat 64 payload))).drop k) ∗
            pointsToBytes (s0.sp + 72#64) ((unpack64 (rev64 (BitVec.ofNat 64 payload))).take k) ∗
            ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data))
          (by rw [hstablen.1]; sep_entail) ?_ ?_
        · intro sf _ _ hf
          rcases hf with ⟨hvf, h21f, hc, hstablef⟩
          obtain ⟨h19f, h26f, h27f⟩ := hc (by omega)
          refine ⟨hvm.trans (hvn.trans hvf), by simpa only [hlen] using h21f, h19f, h26f, h27f, ?_⟩
          unfold nestedEncodeOuterHeaderStable MallocngProcPreserved at *
          simp_all
        · have hout : pointsToBytes data ((encodeHeader ⟨true, payload⟩).map UInt8.toBitVec) =
              (data ↦₈ (247#8 + BitVec.ofNat 8 (8 - k))) ∗
                pointsToBytes (data + 1#64) ((unpack64 (rev64 (BitVec.ofNat 64 payload))).drop k) := by
            have hm := encodeHeader_long_bytes true (BitVec.ofNat 64 payload) (by omega)
            simp only [hv, hwidth, ↓reduceIte] at hm
            rw [hm, pointsToBytes_cons]
            congr 2
            bv_arith
          have hscratch : pointsToBytes (s0.sp + 72#64) ((unpack64 (rev64 (BitVec.ofNat 64 payload))).take k) ∗
              pointsToBytes (s0.sp + 72#64 + BitVec.ofNat 64 k)
                ((unpack64 (rev64 (BitVec.ofNat 64 payload))).drop k) ⊢ memRegion (s0.sp + 72#64) 8 := by
            rw [← hsource]
            exact pointsToBytes_entails_memRegion _ _
          rw [hstablen.1, hlen, hout]
          refine Entails.trans ?_ (Entails.trans (sepConj_mono_right
            (P := ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (1 + (8 - k))) ∗
              ((s0.sp + 16#64) ↦₆₄ copy) ∗ (data ↦₈ (247#8 + BitVec.ofNat 8 (8 - k))) ∗
              pointsToBytes (data + 1#64) ((unpack64 (rev64 (BitVec.ofNat 64 payload))).drop k) ∗
              ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data)) hscratch)
            (by sep_entail))
          sep_entail

end CaseStudies.AlloyRlp.Proofs
