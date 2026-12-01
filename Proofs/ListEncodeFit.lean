module

public import CaseStudies.AlloyRlp.Proofs.ListEncodeSum
public import CaseStudies.AlloyRlp.Proofs.ListEncodeHeader
public import CaseStudies.AlloyRlp.Proofs.ListEncodeLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem listEncode_fit [RlpPlaced] (values : List (BitVec 64)) (initial : List UInt8)
    (hne : values ≠ []) (hfit : listLengthU64 (values.map BitVec.toNat) ≤ initial.length) :
    let prog := rlpPC22.rebase rlpPl22.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_list_u64")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (callSpec rlpMpl
          (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length),
            (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
          (u64Slice values) initial
          (encodeInto (encodeListU64 (values.map BitVec.toNat)) initial) True 8)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈
      [(.x0, a.input), (.x1, BitVec.ofNat 64 values.length),
        (.x2, a.output), (.x3, BitVec.ofNat 64 initial.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp)
  have hx1 := hargs (.x1, BitVec.ofNat 64 values.length) (by simp)
  have hx2 := hargs (.x2, a.output) (by simp)
  have hx3 := hargs (.x3, BitVec.ofNat 64 initial.length) (by simp)
  have hcl0 : alloyRlpMultiLib.CodeLoaded rlpMpl s0.mem := by assumption
  have hinput : 8 * values.length < 2^63 := by
    have hlen : (u64Slice values).length < 2^63 := by assumption
    simpa only [u64Slice_length] using hlen
  have hb : 8 * values.length < 2^64 := by omega
  have hsum_bound := u64PayloadLength_bound values
  have hsum_lt : u64PayloadLength values < 2^64 := by omega
  have hv : (BitVec.ofNat 64 (u64PayloadLength values)).toNat = u64PayloadLength values := by bv_arith
  have hhead := headerLength_bounds true (BitVec.ofNat 64 (u64PayloadLength values))
  rw [hv] at hhead
  have hi : initial.length < 2^64 := by omega
  have hfit_model := hfit
  rw [listLengthU64_model] at hfit_model
  have htotal : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values < 2^64 := by omega
  have hshift : BitVec.ofNat 64 values.length <<< 3 = BitVec.ofNat 64 (8 * values.length) := by bv_arith
  have hnz : BitVec.ofNat 64 values.length ≠ 0#64 := by
    have hl : 0 < values.length := List.length_pos_iff.mpr hne
    bv_arith
  have hcompare : (BitVec.ofNat 64
      (headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values)).ule
      (BitVec.ofNat 64 initial.length) = true := by bv_arith
  have hcompare' : (BitVec.ofNat 64 initial.length).ult
      (BitVec.ofNat 64 (headerLength ⟨true, u64PayloadLength values⟩) +
        BitVec.ofNat 64 (u64PayloadLength values)) = false := by bv_arith
  simp only [scratchBytes, inputBytes]
  refine SepWP.weaken_pre
    (sepConj_mono_right (sepConj_mono_left
      (output_prefix_memRegion a.output (initial.map UInt8.toBitVec)
        (headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values)
        (by simpa only [List.length_map] using hfit_model)))) ?_
  wp_conv_pre =>
    simp only [sepConj_assoc]
    rw [memRegion_split a.output (headerLength ⟨true, u64PayloadLength values⟩)
      (u64PayloadLength values) (by omega),
      memRegion_split_sub a.sp 4096 4008 88,
      memRegion_split_sub a.sp 88 8 80, memRegion_split_sub a.sp 80 16 64]
  apply MultiPlacedLib.seq_codeLoaded (mid := rlpPl22.base + 168#64) hcl0
  wp_steps 14
  repeat' (wp_step; wp_steps)
  refine SepWP.bind_sepPost
    (listEncode_sum true values 0 a.input _ hne hb (by wp_norm_lhs) (by wp_norm_lhs)
      (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs))
    (by sep_frame) ?_
  intro sm hpcm hrunm hregs
  simp only [↓reduceIte] at hpcm
  rcases hregs with ⟨hacc, hout, hsp, hlr, hcs, hproc0⟩
  simp only [wp_norm, arm64_norm] at hproc0
  split_callee_saved hcs
  simp only [Nat.zero_add, wp_norm, arm64_norm] at hacc hout hsp hlr
  wp_steps 12
  refine SepWP.bind_sepPost
    (listEncode_sum false values 0 a.input _ hne hb (by wp_norm_lhs) (by wp_norm_lhs)
      (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs))
    (by sep_frame) ?_
  intro sh hpch hrunh hregs2
  simp only [Bool.false_eq_true, ↓reduceIte] at hpch
  rcases hregs2 with ⟨hacch, houth, hsph, hlrh, hcsh, hproc1⟩
  simp only [wp_norm, arm64_norm] at hproc1
  split_callee_saved hcsh
  simp only [Nat.zero_add, wp_norm, arm64_norm] at hacch houth hsph hlrh
  apply SepWP.done hpch hrunh
  intro hcl_header
  apply MultiPlacedLib.seq_codeLoaded (mid := rlpPl22.base + 320#64) hcl_header
  refine SepWP.bind_sepPost
    (listEncode_header (u64PayloadLength values) initial.length a.output sh
      hsum_lt hi (by omega) hpch hrunh
      (by simp only [State.spAligned, hsph]; bv_arith)
      hcl_header hacch (by wp_norm_lhs) (by wp_norm_lhs))
    (by sep_frame) ?_
  intro sl hpcl hrunl hregsl
  rcases hregsl with ⟨houtl, hcapl, hinl, hcountl, hstablel⟩
  rcases hstablel with ⟨hspl, h19l, hfpl, h25l, h26l, h27l, h28l, hvregsl, hproc2⟩
  simp only [wp_norm, arm64_norm] at hproc2
  apply SepWP.done hpcl hrunl
  intro hcl_loop
  refine SepWP.bind_sepPost
    (listEncode_loop values (initial.length - headerLength ⟨true, u64PayloadLength values⟩)
      a.input (a.output + BitVec.ofNat 64 (headerLength ⟨true, u64PayloadLength values⟩)) sl
      hne hb (by omega) (by omega) hpcl hrunl
      (by simp only [State.spAligned, hspl, hsph]; bv_arith)
      hcl_loop (by wp_norm_lhs) houtl hcapl (by wp_norm_lhs))
    (by sep_frame) ?_
  intro sf hpcf hrunf hregsf
  rcases hregsf with ⟨hcapf, hstablef⟩
  rcases hstablef with ⟨hspf, h19f, hfpf, h25f, h26f, h27f, h28f, hvregsf, hproc3⟩
  simp only [wp_norm, arm64_norm] at hproc3
  wp_steps
  repeat' (wp_step; wp_steps)
  change (encodeListU64 (values.map BitVec.toNat)).length ≤ initial.length at hfit
  have hlength : (encodeListU64 (values.map BitVec.toNat)).length =
      headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values :=
    listLengthU64_model values
  simp only [encodeInto, hlength, hfit_model, ↓reduceIte]
  rw [encodeListU64_model]
  simp only [List.map_append, pointsToBytes_append, List.length_map,
    List.length_append, u64Payload_length, ← List.map_drop]
  rw [memRegion_split_sub a.sp 4096 4008 88,
    memRegion_split_sub a.sp 88 8 80, memRegion_split_sub a.sp 80 16 64,
    memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
    memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
    memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  wp_conv_pre =>
    rw [hspl, hsph, hsp]
    rw [show a.sp - 96#64 + 8#64 = a.sp - 88#64 by bv_lin]
  simp only [show (encodeHeader ⟨true, u64PayloadLength values⟩).length =
    headerLength ⟨true, u64PayloadLength values⟩ from rfl, BitVec.ofNat_add]
  have hproc : NonHeapProcPreserved s0 sf :=
    nonHeapProc_trans (s0 := s0) (sm := sl) (sf := sf)
      (nonHeapProc_trans (s0 := s0) (sm := sh) (sf := sl)
        (nonHeapProc_trans (s0 := s0) (sm := sm) (sf := sh) hproc0 hproc1) hproc2) hproc3
  rcases hproc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
  wp_done

end CaseStudies.AlloyRlp.Proofs
