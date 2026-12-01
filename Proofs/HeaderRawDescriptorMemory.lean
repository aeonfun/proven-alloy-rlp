module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanLoop
public import CaseStudies.AlloyRlp.Proofs.HeaderRawConvert

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib

/-- Physical borrowed-slice descriptors copied from the stack cache. -/
def rawSliceDescriptorBytes (input : BitVec 64) (spans : List (Nat × Nat)) : List UInt8 :=
  spans.flatMap fun span => wordLE (input + BitVec.ofNat 64 span.1).toNat ++ wordLE span.2

theorem rawSliceDescriptorBytes_length (input : BitVec 64) (spans : List (Nat × Nat)) :
    (rawSliceDescriptorBytes input spans).length = 16 * spans.length := by
  induction spans with
  | nil => simp [rawSliceDescriptorBytes]
  | cons span spans ih =>
    simp only [rawSliceDescriptorBytes, List.flatMap_cons, List.length_append,
      wordLE_length] at *
    simp only [List.length_cons]
    omega

theorem rawSliceDescriptors_bytes (data input : BitVec 64) (spans : List (Nat × Nat)) :
    rawSliceDescriptors data input spans =
      pointsToBytes data ((rawSliceDescriptorBytes input spans).map UInt8.toBitVec) := by
  induction spans generalizing data with
  | nil => simp [rawSliceDescriptors, rawSliceDescriptorBytes]
  | cons span spans ih =>
    simp only [rawSliceDescriptors, rawSliceDescriptorBytes, List.flatMap_cons,
      List.map_append, pointsToBytes_append, List.length_map, List.length_append,
      wordLE_length]
    simp only [wordLE_bytes, ← pointsTo64_eq_pointsToBytes, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Nat.reduceAdd]
    rw [ih]
    ac_rfl

/-- Below the cache threshold, exact contiguous descriptor bytes are available
for the actual stock memcpy call. No descriptor capacity is rounded. -/
theorem rawScanCachePost_descriptors (cache input : BitVec 64) (count : Nat)
    (spans : List (Nat × Nat)) (hc : count + spans.length ≤ 32) :
    rawScanCachePost cache input count spans =
      rawSliceDescriptors (cache + BitVec.ofNat 64 (16 * count)) input spans ∗
      rawScanCacheTail cache (count + spans.length) := by
  induction spans generalizing count with
  | nil => simp [rawScanCachePost, rawSliceDescriptors]
  | cons span spans ih =>
    have hcount : count < 32 := by simp only [List.length_cons] at hc; omega
    have htail : count + 1 + spans.length ≤ 32 := by simp only [List.length_cons] at hc; omega
    have hnext : cache + BitVec.ofNat 64 (16 * count) + 16#64 =
        cache + BitVec.ofNat 64 (16 * (count + 1)) := by bv_arith
    simp only [rawScanCachePost, hcount, ↓reduceIte, rawSliceDescriptors, ih (count + 1) htail]
    rw [hnext, show count + (span :: spans).length = count + 1 + spans.length by simp; omega]
    ac_rfl

/-- Any first-pass cache, including a truncated cache for more than 32 items,
can be returned as the caller's original scratch region. -/
theorem rawScanCachePost_forget (cache input : BitVec 64) (count : Nat)
    (spans : List (Nat × Nat)) :
    rawScanCachePost cache input count spans ⊢ rawScanCacheTail cache count := by
  induction spans generalizing count with
  | nil => exact Entails.refl _
  | cons span spans ih =>
    by_cases hc : count < 32
    · simp only [rawScanCachePost, hc, ↓reduceIte]
      rw [raw_scan_cache_split cache count]
      simp only [hc, ↓reduceIte]
      have hslot : ((cache + BitVec.ofNat 64 (16 * count)) ↦₆₄
          (input + BitVec.ofNat 64 span.1)) ∗
          ((cache + BitVec.ofNat 64 (16 * count) + 8#64) ↦₆₄ BitVec.ofNat 64 span.2) ⊢
          memRegion (cache + BitVec.ofNat 64 (16 * count)) 16 := by
        rw [memRegion_split _ 8 8 (by decide)]
        exact sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _)
      exact Entails.trans (by sep_entail) (sepConj_mono hslot (ih (count + 1)))
    · simp only [rawScanCachePost, rawScanCacheTail, hc, ↓reduceIte]
      exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
