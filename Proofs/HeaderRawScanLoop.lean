module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanItem

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

def rawScanCacheTail (cache : BitVec 64) (count : Nat) : SepProp :=
  if count < 32 then memRegion (cache + BitVec.ofNat 64 (16 * count)) (16 * (32 - count))
  else emp

/-- The initialized cache prefix contains original item slices, including each
item's header. Unused slots remain owned but have no specified contents. -/
def rawScanCachePost (cache input : BitVec 64) (count : Nat) : List (Nat × Nat) → SepProp
  | [] => rawScanCacheTail cache count
  | span :: spans =>
    if count < 32 then
      ((cache + BitVec.ofNat 64 (16 * count)) ↦₆₄ (input + BitVec.ofNat 64 span.1)) ∗
      ((cache + BitVec.ofNat 64 (16 * count) + 8#64) ↦₆₄ BitVec.ofNat 64 span.2) ∗
      rawScanCachePost cache input (count + 1) spans
    else emp

theorem raw_scan_cache_split (cache : BitVec 64) (count : Nat) :
    rawScanCacheTail cache count =
      (if count < 32 then memRegion (cache + BitVec.ofNat 64 (16 * count)) 16 else emp) ∗
      rawScanCacheTail cache (count + 1) := by
  by_cases hc : count < 32
  · have hs : 16 * (32 - count) = 16 + 16 * (32 - (count + 1)) := by omega
    have hp : cache + BitVec.ofNat 64 (16 * count) + 16#64 =
        cache + BitVec.ofNat 64 (16 * (count + 1)) := by bv_arith
    simp only [rawScanCacheTail, hc, ↓reduceIte, hs]
    rw [memRegion_split _ 16 (16 * (32 - (count + 1))) (by omega), hp]
    by_cases hn : count + 1 < 32
    · simp only [hn, ↓reduceIte]
    · have hz : 32 - (count + 1) = 0 := by omega
      simp only [hn, ↓reduceIte, hz, Nat.mul_zero, memRegion_zero]
  · have hn : ¬count + 1 < 32 := by omega
    simp only [rawScanCacheTail, hc, hn, ↓reduceIte, emp_sepConj]

/-- The complete successful first pass over an arbitrary shallow list payload.
The count is obtained by executing every real iteration; only 32 descriptors
are cached, regardless of the total number of items. -/
theorem raw_scan_loop [RlpRawPlaced] (bytes : List UInt8) (offset count : Nat)
    (spans : List (Nat × Nat)) (input cache : BitVec 64) (s0 : State)
    (hne : bytes ≠ [])
    (hs : rawItemSpans bytes.length offset bytes = .ok spans)
    (hb : count + bytes.length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx10 : s0.readReg64 .x10 = cache)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hx13 : s0.readReg64 .x13 = input + BitVec.ofNat 64 offset)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 count)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 900#64)
      s0 (inputBytes (input + BitVec.ofNat 64 offset) bytes ∗ rawScanCacheTail cache count)
      (sepPost (fun sf => rawScanCallerStable s0 sf ∧ sf.readReg64 .x8 = 0#64 ∧
        sf.readReg64 .x13 = input + BitVec.ofNat 64 (offset + bytes.length) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (count + spans.length))
        (inputBytes (input + BitVec.ofNat 64 offset) bytes ∗ rawScanCachePost cache input count spans)) := by
  induction bytes using (measure List.length).wf.induction generalizing offset count spans s0 with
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
          have hitem := raw_scan_item s0 first tail header off count hd (by omega)
            (by simp only [List.length_cons] at *; omega) hx8 hx11 hx12 hx22 hsp hpc hrun
          wp_conv_pre => rw [raw_scan_cache_split cache count]
          refine SepWP.bind_sepPost hitem
            (F := rawScanCacheTail cache (count + 1)) ?_ ?_
          · simp only [rawScanSlot, hx13, hx10]; sep_entail
          · intro sm hpcm hrunm ⟨hst, h8m, h13m, h22m⟩
            have h10m : sm.readReg64 .x10 = cache := by
              unfold rawScanCallerStable at hst; simp_all
            have h11m : sm.readReg64 .x11 = 4294967223#64 := by
              unfold rawScanCallerStable at hst; simp_all
            have h12m : sm.readReg64 .x12 = 4294967287#64 := by
              unfold rawScanCallerStable at hst; simp_all
            have hspm : (sm.sp &&& 15#64 == 0#64) = true := by
              unfold rawScanCallerStable at hst; simp_all
            have hptr : s0.readReg64 .x13 + BitVec.ofNat 64 size =
                input + BitVec.ofNat 64 (offset + size) := by rw [hx13]; bv_arith
            have hptrEnd : input + BitVec.ofNat 64 (offset + size) + BitVec.ofNat 64 rest.length =
                input + BitVec.ofNat 64 (offset + (first :: tail).length) := by bv_arith
            by_cases hrest : rest = []
            · have hzero : (first :: tail).length = size := by
                have := List.length_eq_zero_iff.mpr hrest; omega
              have hremaining : remaining = [] := by simpa [hrest, rawItemSpans] using ht.symm
              subst remaining
              simp only [hsize, hzero, ↓reduceIte, ite_true] at hpcm
              apply SepWP.done hpcm hrunm
              unfold sepPost
              refine ⟨⟨hst, ?_, ?_, ?_⟩, ?_⟩
              · simpa only [hsize, hzero, Nat.sub_self] using h8m
              · simpa only [hsize, hzero, hptr] using h13m
              · simpa only [List.length_cons, List.length_nil] using h22m
              · simp only [rawScanCachePost, rawScanSlotPost, hx10, hx13]
                by_cases hc : count < 32
                · simp only [hc, ↓reduceIte]; sep_entail
                · have hn : ¬count + 1 < 32 := by omega
                  simp only [hc, hn, ↓reduceIte, rawScanCacheTail, sepConj_emp]
                  sep_entail
            · have hnonzero : (first :: tail).length ≠ size := by
                intro hz; apply hrest; apply List.eq_nil_of_length_eq_zero; omega
              simp only [hsize, hnonzero, ↓reduceIte] at hpcm
              have hprefix : (first :: tail).take size ++ rest = first :: tail := by
                exact List.take_append_drop size (first :: tail)
              have hsplit : inputBytes (s0.readReg64 .x13) (first :: tail) =
                  inputBytes (s0.readReg64 .x13) ((first :: tail).take size) ∗
                  inputBytes (input + BitVec.ofNat 64 (offset + size)) rest := by
                conv => lhs; rw [← hprefix]
                simp only [inputBytes, List.map_append, pointsToBytesRO_append, List.length_map,
                  List.length_take, Nat.min_eq_left hsizele, hsize, hptr]
              refine SepWP.done_sepPost
                (ih rest (by change rest.length < (first :: tail).length; omega) (offset + size) (count + 1)
                  remaining sm hrest ht (by omega)
                  (by simpa only [hsize, hrlen] using h8m) h10m h11m h12m
                  (by simpa only [hsize, hptr] using h13m) h22m hspm hpcm hrunm)
                (F := inputBytes (s0.readReg64 .x13) ((first :: tail).take size) ∗
                  rawScanSlotPost s0 count size) ?_ ?_ ?_
              · rw [hsplit]; sep_entail
              · intro sf _ _ ⟨hst', h8f, h13f, h22f⟩
                refine ⟨rawScanCallerStable_trans hst hst', h8f, ?_, ?_⟩
                · have hadd : offset + size + rest.length = offset + (first :: tail).length := by omega
                  simpa only [hadd] using h13f
                · simpa only [List.length_cons, show count + (remaining.length + 1) =
                    count + 1 + remaining.length by omega] using h22f
              · rw [← hx13, hsplit]
                simp only [rawScanCachePost, rawScanSlotPost, hx10, hx13]
                by_cases hc : count < 32
                · simp only [hc, ↓reduceIte]; sep_entail
                · have hn : ¬count + 1 < 32 := by omega
                  have hempty : rawScanCachePost cache input (count + 1) remaining = emp := by
                    cases remaining <;> simp [rawScanCachePost, rawScanCacheTail, hn]
                  simp only [hc, ↓reduceIte, hempty]; sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
