module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSecondItem

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Borrowed Rust slice descriptors, retaining the encoded child header. -/
def rawSliceDescriptors (data input : BitVec 64) : List (Nat × Nat) → SepProp
  | [] => emp
  | span :: spans =>
    (data ↦₆₄ (input + BitVec.ofNat 64 span.1)) ∗
    ((data + 8#64) ↦₆₄ BitVec.ofNat 64 span.2) ∗
    rawSliceDescriptors (data + 16#64) input spans

/-- Complete second pass into the pre-counted allocation. Every revalidated
child is stored by the real push block; no growth or malformed-child edge is
assumed away. The successful shallow partition proves each such guard. -/
theorem raw_second_loop [RlpRawPlaced] (bytes : List UInt8) (offset written capacity : Nat)
    (spans : List (Nat × Nat)) (input data fp : BitVec 64) (s0 : State)
    (hne : bytes ≠ [])
    (hs : rawItemSpans bytes.length offset bytes = .ok spans)
    (hb : bytes.length < 2^64) (hcap : 16 * capacity < 2^64)
    (hroom : written + spans.length ≤ capacity)
    (hx8 : s0.readReg64 .x8 = data)
    (hx15 : s0.readReg64 .x15 = 4294967223#64)
    (hx16 : s0.readReg64 .x16 = 4294967287#64)
    (hx19 : s0.readReg64 .x19 = input + BitVec.ofNat 64 offset)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 written)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 bytes.length)
    (hx29 : s0.readReg64 .x29 = fp)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 1696#64)
      s0 (inputBytes (input + BitVec.ofNat 64 offset) bytes ∗
        rawSecondLocals fp capacity written ∗
        memRegion (data + BitVec.ofNat 64 (16 * written)) (16 * spans.length))
      (sepPost (fun sf => rawSecondCallerStable s0 sf ∧ sf.readReg64 .x24 = 0#64 ∧
        sf.readReg64 .x19 = input + BitVec.ofNat 64 (offset + bytes.length) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (written + spans.length))
        (inputBytes (input + BitVec.ofNat 64 offset) bytes ∗
          rawSecondLocals fp capacity (written + spans.length) ∗
          rawSliceDescriptors (data + BitVec.ofNat 64 (16 * written)) input spans)) := by
  have hcapNat : capacity < 2^64 := by omega
  induction bytes using (measure List.length).wf.induction generalizing offset written spans s0 with
  | h bytes ih =>
    cases bytes with
    | nil => contradiction
    | cons first tail =>
      rw [spans_cons] at hs
      cases hd : decodeHeader (first :: tail) with
      | error e => simp [hd, Except.mapError, Except.bind, Bind.bind] at hs
      | ok result =>
        rcases result with ⟨header, off⟩
        let size := off + header.payloadLength
        let rest := (first :: tail).drop size
        have hsize : off + header.payloadLength = size := rfl
        have hrestEq : (first :: tail).drop size = rest := rfl
        have hp := header_progress (first :: tail) header off hd
        have hsizele : size ≤ (first :: tail).length := hp.2
        have hrlen : rest.length = (first :: tail).length - size := by simp [rest]
        cases ht : rawItemSpans rest.length (offset + size) rest with
        | error e => simp [hd, Except.mapError, Except.bind, Bind.bind, hsize, hrestEq, ht] at hs
        | ok remaining =>
          have he : spans = (offset, size) :: remaining := by
            simpa only [hd, Except.mapError, Except.bind, Bind.bind, hsize, hrestEq,
              ht, Except.ok.injEq] using hs.symm
          subst spans
          have hroom' : written < capacity := by simp only [List.length_cons] at hroom; omega
          have htailroom : written + 1 + remaining.length ≤ capacity := by
            simp only [List.length_cons] at hroom; omega
          have hmemlen : 16 * (remaining.length + 1) = 16 + 16 * remaining.length := by omega
          have hnextData : data + BitVec.ofNat 64 (16 * written) + 16#64 =
              data + BitVec.ofNat 64 (16 * (written + 1)) := by bv_arith
          wp_conv_pre => rw [List.length_cons, hmemlen,
            memRegion_split (data + BitVec.ofNat 64 (16 * written)) 16 (16 * remaining.length) (by omega)]
          refine SepWP.bind_sepPost
            (raw_second_item s0 first tail header off written capacity hd hb hcapNat hroom'
              hx24 hx15 hx16 hx22 hpc hrun)
            (F := memRegion (data + BitVec.ofNat 64 (16 * (written + 1))) (16 * remaining.length))
            (by rw [hx19, hx8, hx29, hnextData]; sep_entail) ?_
          intro sm hpcm hrunm ⟨hst, h24m, h19m, h22m⟩
          have h8m : sm.readReg64 .x8 = data := by unfold rawSecondCallerStable at hst; simp_all
          have h15m : sm.readReg64 .x15 = 4294967223#64 := by unfold rawSecondCallerStable at hst; simp_all
          have h16m : sm.readReg64 .x16 = 4294967287#64 := by unfold rawSecondCallerStable at hst; simp_all
          have h29m : sm.readReg64 .x29 = fp := by unfold rawSecondCallerStable at hst; simp_all
          have hptr : s0.readReg64 .x19 + BitVec.ofNat 64 size =
              input + BitVec.ofNat 64 (offset + size) := by rw [hx19]; bv_arith
          by_cases hrest : rest = []
          · have hzero : (first :: tail).length = size := by
              have := List.length_eq_zero_iff.mpr hrest; omega
            have hremaining : remaining = [] := by simpa [hrest, rawItemSpans] using ht.symm
            subst remaining
            simp only [hsize, hzero, ↓reduceIte] at hpcm
            apply SepWP.done hpcm hrunm
            unfold sepPost
            refine ⟨⟨hst, ?_, ?_, ?_⟩, ?_⟩
            · simpa only [hsize, hzero, Nat.sub_self] using h24m
            · simpa only [hsize, hzero, hptr] using h19m
            · simpa only [List.length_cons, List.length_nil] using h22m
            · simp only [rawSliceDescriptors, List.length_cons, List.length_nil, Nat.zero_add,
                Nat.mul_zero, memRegion_zero, hx8, hx19, hx29, hsize, sepConj_emp]
              sep_entail
          · have hnonzero : (first :: tail).length ≠ size := by
              intro hz; apply hrest; apply List.eq_nil_of_length_eq_zero; omega
            simp only [hsize, hnonzero, ↓reduceIte] at hpcm
            have hprefix : (first :: tail).take size ++ rest = first :: tail := by
              exact List.take_append_drop size (first :: tail)
            have hsplit : inputBytes (s0.readReg64 .x19) (first :: tail) =
                inputBytes (s0.readReg64 .x19) ((first :: tail).take size) ∗
                inputBytes (input + BitVec.ofNat 64 (offset + size)) rest := by
              conv => lhs; rw [← hprefix]
              simp only [inputBytes, List.map_append, pointsToBytesRO_append, List.length_map,
                List.length_take, Nat.min_eq_left hsizele, hptr]
            refine SepWP.done_sepPost
              (ih rest (by change rest.length < (first :: tail).length; omega) (offset + size) (written + 1)
                remaining sm hrest ht (by omega) htailroom h8m h15m h16m
                (by simpa only [hsize, hptr] using h19m) h22m
                (by simpa only [hsize, hrlen] using h24m) h29m hpcm hrunm)
              (F := inputBytes (s0.readReg64 .x19) ((first :: tail).take size) ∗
                ((data + BitVec.ofNat 64 (16 * written)) ↦₆₄ s0.readReg64 .x19) ∗
                ((data + BitVec.ofNat 64 (16 * written) + 8#64) ↦₆₄ BitVec.ofNat 64 size))
              (by rw [hsplit, hx8, hx29, hsize]; sep_entail) ?_ ?_
            · intro sf _ _ ⟨hst', h24f, h19f, h22f⟩
              refine ⟨rawSecondCallerStable_trans hst hst', h24f, ?_, ?_⟩
              · have hadd : offset + size + rest.length = offset + (first :: tail).length := by omega
                simpa only [hadd] using h19f
              · simpa only [List.length_cons, show written + (remaining.length + 1) =
                  written + 1 + remaining.length by omega] using h22f
            · rw [← hx19, hsplit]
              simp only [rawSliceDescriptors, hx19, List.length_cons,
                show written + (remaining.length + 1) = written + 1 + remaining.length by omega]
              rw [hnextData]
              sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
