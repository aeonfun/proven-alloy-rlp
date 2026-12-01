module

public import CaseStudies.AlloyRlp.Proofs.IterEncodeItem

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Iter
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem listEncode_loop [RlpTierCPlaced] (vs : List (BitVec 64)) (cap : Nat)
    (p out : BitVec 64) (s0 : State)
    (hne : vs ≠ []) (hb : 8 * vs.length < 2^64)
    (hcap : cap < 2^64) (hfit : u64PayloadLength vs ≤ cap)
    (hpc : s0.pc = tcPl2.base + 320#64) (hrun : s0.status = .Running)
    (hsp_align : s0.spAligned = true)
    (hcl : alloyRlpTierCMultiLib.CodeLoaded tcMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = p)
    (hx2 : s0.readReg64 .x2 = out)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 cap)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 (8 * vs.length)) :
    SepWP (tcPC2.rebase tcPl2.base (fun _ => none)) (tcPl2.base + 472#64) s0
      (pointsToBytesRO p ((u64Slice vs).map UInt8.toBitVec) ∗
        memRegion out (u64PayloadLength vs) ∗ memRegion (s0.sp + 8#64) 8)
      (sepPost (fun sf =>
        sf.readReg64 .x24 = BitVec.ofNat 64 (cap - u64PayloadLength vs) ∧ listEncodeStable s0 sf)
        (pointsToBytesRO p ((u64Slice vs).map UInt8.toBitVec) ∗
          pointsToBytes out ((u64Payload vs).map UInt8.toBitVec) ∗
          memRegion (s0.sp + 8#64) 8)) := by
  induction vs generalizing cap p out s0 with
  | nil => exact False.elim (hne rfl)
  | cons v vs ih =>
    have hrem : 8 * (vs.length + 1) < 2^64 := by simpa only [List.length_cons] using hb
    have hfitv : u64Length v.toNat ≤ cap := by rw [u64PayloadLength_cons] at hfit; omega
    have hcap' : cap - u64Length v.toNat < 2^64 := by omega
    have hfit' : u64PayloadLength vs ≤ cap - u64Length v.toNat := by
      rw [u64PayloadLength_cons] at hfit; omega
    wp_conv_pre => rw [u64Slice_cons_ro, u64PayloadLength_cons,
      memRegion_split out (u64Length v.toNat) (u64PayloadLength vs) (by omega)]
    apply MultiPlacedLib.seq_codeLoaded
      (mid := tcPl2.base + (if vs.length = 0 then 472#64 else 320#64)) hcl
    refine SepWP.bind_sepPost
      (listEncode_item v vs.length cap p out s0 hrem hcap hfitv hpc hrun hsp_align hcl
        hx20 hx2 hx24 (by simpa only [List.length_cons] using hx23))
      (F := pointsToBytesRO (p + 8#64) ((u64Slice vs).map UInt8.toBitVec) ∗
        memRegion (out + BitVec.ofNat 64 (u64Length v.toNat)) (u64PayloadLength vs))
      (by sep_frame) ?_
    intro sm hpcm hrunm hregs
    rcases hregs with ⟨hout, hin, hcapacity, hcount, hstable⟩
    apply SepWP.done hpcm hrunm
    intro hcl_next
    rcases hstable with ⟨hsp, h19, hfp, h25, h26, h27, h28, hvregs, hproc⟩
    by_cases ht : vs = []
    · subst vs
      simp only [List.length_nil, ↓reduceIte] at hpcm
      rw [u64Slice_cons_ro]
      simp only [u64PayloadLength_cons, u64PayloadLength_nil, Nat.add_zero,
        u64Payload_cons, u64Payload_nil, List.append_nil,
        u64Slice, List.map_nil, List.flatten_nil, pointsToBytesRO_nil, sepConj_emp,
        memRegion_zero, listEncodeStable]
      rcases hproc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
      wp_done
    · have hbt : 8 * vs.length < 2^64 := by simp only [List.length_cons] at hb; omega
      have hln : vs.length ≠ 0 := fun hz => ht (List.length_eq_zero_iff.mp hz)
      simp only [hln, ↓reduceIte] at hpcm
      refine SepWP.done_sepPost
        (ih (cap - u64Length v.toNat) (p + 8#64)
          (out + BitVec.ofNat 64 (u64Length v.toNat)) sm ht hbt hcap' hfit'
          hpcm hrunm (by simpa only [State.spAligned, hsp] using hsp_align)
          hcl_next hin hout hcapacity hcount)
        (F := pointsTo64RO p v ∗ pointsToBytes out ((encodeU64 v.toNat).map UInt8.toBitVec))
        (by rw [hsp]; sep_frame) ?_ ?_
      · intro sf _ _ hsf
        rcases hsf with ⟨hcapacity', hstable'⟩
        rcases hstable' with ⟨hsp', h19', hfp', h25', h26', h27', h28', hvregs', hproc'⟩
        simp only [u64PayloadLength_cons, listEncodeStable, Nat.sub_sub] at *
        exact ⟨hcapacity', hsp'.trans hsp, h19'.trans h19, hfp'.trans hfp,
          h25'.trans h25, h26'.trans h26, h27'.trans h27, h28'.trans h28,
          hvregs'.trans hvregs, nonHeapProc_trans hproc hproc'⟩
      · simp only [u64Slice_cons_ro, u64Payload_cons, List.map_append,
          pointsToBytes_append, List.length_map, hsp]
        sep_entail

end CaseStudies.AlloyRlp.Proofs.Iter
