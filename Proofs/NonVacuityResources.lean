module

public import CaseStudies.AlloyRlp.Proofs.NonVacuityModel
public import CaseStudies.AlloyRlp.Proofs.TierCRawResources
public import CaseStudies.AlloyRlp.Proofs.TierCPrefixResources
public import CaseStudies.AlloyRlp.Proofs.TierCWordEncodeResources

@[expose] public section
namespace CaseStudies.AlloyRlp.ResourceWitnesses
open CaseStudies.AlloyRlp.NonVacuity
open Arm64 VerifiedLibraries.Mallocng
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-- Previous word-encoder profile numbers, retained for compatibility. -/
theorem tierCWordEncode_mib_numbers :
    tierCProfileMappedReserve (modelContext 0) (tierCWordEncodeProfile 131072) +
      tierCProfileStepReserve (modelContext 0) (tierCWordEncodeProfile 131072) = 155222016 ∧
    tierCProfileVirtualReserve (modelContext 0) (tierCWordEncodeProfile 131072) = 3216736256 := by
  decide +kernel

theorem tierCWordEncode_resource_mib :
    TierCProfileResourcesFit (modelContext 0) (tierCWordEncodeProfile 131072)
      { physMemAvail := 167772160 : State } := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  intro a ha
  change (Memory.empty.perm a).mapped = true at ha
  simp [Memory.empty, Memory.perm] at ha

/-- The optimum resource-only context. Any actual placed call also needs a
nonempty static cover, so this is an upper bound for every executable witness. -/
def minimalContext : HeapContext := { modelContext 0 with staticIvs := [] }

theorem tierC_resource_limit_attained :
    TierCHeapResourcesFit minimalContext 356785
      { physMemAvail := 563901733888 : State } := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by simp [minimalContext], by decide +kernel⟩
  intro a ha
  change (Memory.empty.perm a).mapped = true at ha
  simp [Memory.empty, Memory.perm] at ha

/-- Larger entry budgets and any static intervals only worsen the bound.
The next integer already exceeds the entire 48-bit address space. -/
theorem tierC_resource_limit_upper (h : HeapContext) (n : Nat) (hn : 356786 ≤ n) :
    2^48 < tierCVirtualReserve h n := by
  have hcount : 178401 ≤ tierCPeakCount h n := by
    unfold tierCPeakCount tierCAddedCount
    omega
  have hcost : 11714522496 ≤ tierCPeakCost h n := by
    unfold tierCPeakCost tierCAddedCost tierCAddedCount tierCMaxRequest MallocngMinBlockCost
    omega
  have hstep : 787128320 ≤ tierCStepReserve h n := by
    unfold tierCStepReserve MallocngStepBound tierCMaxRequest pageAlignUp MallocngBaseOverhead
    change 787128320 ≤ (64 * n + 256 + 8192 + (4096 - 1)) / 4096 * 4096 +
      32 * 1024 * 1024 + 4096 * tierCPeakCount h n
    omega
  have hmapped : 563117762560 ≤ tierCMappedReserve h n := by
    unfold tierCMappedReserve MallocngBaseOverhead MallocngLinearFactor
    omega
  have hp : (80 + 2 * 178401) * (787128320 + 4096) ≤
      (h.staticIvs.length + 80 + 2 * tierCPeakCount h n) * (tierCStepReserve h n + 4096) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold tierCVirtualReserve
  omega

/-- Exact largest charged size for the coarse default resource predicate over
any heap context and state, allowing the optimal empty static cover. -/
theorem tierC_resource_limit_exact (h : HeapContext) (n : Nat) (s : State)
    (hf : TierCHeapResourcesFit h n s) : n ≤ 356785 := by
  have hu := hf.2.2.2.2
  have hn : ¬ 356786 ≤ n := fun hn => Nat.not_lt_of_ge hu (tierC_resource_limit_upper h n hn)
  omega

/-- The encoder's new precondition covers strictly more states than its
old whole-input profile, even before accounting for unused caller mappings. -/
theorem tierCWordEncode_resource_strict :
    TierCProfileResourcesFit (modelContext 0) (tierCWordEncodeProfile 131072)
      { physMemAvail := 167772160 : State } ∧
    ¬ TierCHeapResourcesFit (modelContext 0) 1048576 { physMemAvail := 167772160 : State } := by
  refine ⟨tierCWordEncode_resource_mib, ?_⟩
  intro hf
  have hh := tierC_resource_limit_exact _ _ _ hf
  omega

/-- Exact boundary numbers, in bytes, checked by the Lean kernel. -/
theorem tierC_resource_limit_numbers :
    tierCMappedReserve minimalContext 356785 + tierCStepReserve minimalContext 356785 = 563901733888 ∧
    tierCVirtualReserve minimalContext 356785 = 281474256641024 ∧
    tierCVirtualReserve minimalContext 356786 = 281477295843328 := by decide +kernel

/-- A nonempty static cover costs an additional step-sized VA gap. Even a
zero-length cover interval excludes the next two input sizes at the optimum. -/
theorem tierC_resource_limit_with_static (h : HeapContext) (n : Nat) (s : State)
    (hstatic : 0 < h.staticIvs.length) (hf : TierCHeapResourcesFit h n s) : n ≤ 356783 := by
  have hu := hf.2.2.2.2
  have hn : ¬ 356784 ≤ n := by
    intro hn
    have hcount : 178400 ≤ tierCPeakCount h n := by
      unfold tierCPeakCount tierCAddedCount
      omega
    have hcost : 11714456832 ≤ tierCPeakCost h n := by
      unfold tierCPeakCost tierCAddedCost tierCAddedCount tierCMaxRequest MallocngMinBlockCost
      omega
    have hstep : 787124224 ≤ tierCStepReserve h n := by
      unfold tierCStepReserve MallocngStepBound tierCMaxRequest pageAlignUp MallocngBaseOverhead
      change 787124224 ≤ (64 * n + 256 + 8192 + (4096 - 1)) / 4096 * 4096 +
        32 * 1024 * 1024 + 4096 * tierCPeakCount h n
      omega
    have hmapped : 563114606592 ≤ tierCMappedReserve h n := by
      unfold tierCMappedReserve MallocngBaseOverhead MallocngLinearFactor
      omega
    have hp : (81 + 2 * 178400) * (787124224 + 4096) ≤
        (h.staticIvs.length + 80 + 2 * tierCPeakCount h n) * (tierCStepReserve h n + 4096) :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold tierCVirtualReserve at hu
    omega
  omega

/-- Our actual loaded-code models use one static cover of 0x6001000 bytes;
356783 is also attainable within that concrete resource envelope. -/
theorem tierC_concrete_layout_limit_numbers :
    TierCArithmetic 356783 ∧
    tierCVirtualReserve (modelContext 0) 356783 = 281472105243648 ∧
    tierCVirtualReserve (modelContext 0) 356784 = 281475144433664 := by decide +kernel

/-- Even the maximum possible descriptor count for a 1 MiB input fits 96 MiB
of physical memory, with the concrete model's static-code cover. -/
theorem tierCRaw_resource_mib_count :
    TierCRawResourcesFit (modelContext 0) 1048576
      { physMemAvail := 100663296 : State } := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  intro a ha
  change (Memory.empty.perm a).mapped = true at ha
  simp [Memory.empty, Memory.perm] at ha

theorem tierCRaw_resource_mib (bytes : List UInt8) (hlen : bytes.length ≤ 1048576) :
    TierCRawResourcesFit (modelContext 0) (decodeRawResult bytes).spans.length
      { physMemAvail := 100663296 : State } :=
  Proofs.tierCRawResourcesFit_mono _ _ _ _
    (Nat.le_trans (Proofs.raw_spans_length_le bytes) hlen) tierCRaw_resource_mib_count

private theorem raw_resource_strict_of_length (bytes : List UInt8) (hlen : bytes.length = 1048576) :
    bytes.length = 1048576 ∧
      TierCRawResourcesFit (modelContext 0) (decodeRawResult bytes).spans.length
        { physMemAvail := 100663296 : State } ∧
      ¬ TierCHeapResourcesFit (modelContext 0) bytes.length
        { physMemAvail := 100663296 : State } := by
  refine ⟨hlen, tierCRaw_resource_mib bytes (Nat.le_of_eq hlen), ?_⟩
  intro hf
  have hh := tierC_resource_limit_exact _ _ _ hf
  omega

/-- A concrete 1 MiB input is covered by the new resources and excluded by
the old ones. Its first byte is an empty list; the entire suffix is unused. -/
theorem tierCRaw_resource_strict :
    let bytes : List UInt8 := 0xc0 :: List.replicate 1048575 0;
    bytes.length = 1048576 ∧
      TierCRawResourcesFit (modelContext 0) (decodeRawResult bytes).spans.length
        { physMemAvail := 100663296 : State } ∧
      ¬ TierCHeapResourcesFit (modelContext 0) bytes.length
        { physMemAvail := 100663296 : State } :=
  raw_resource_strict_of_length _
    (Eq.trans (List.length_cons (a := (0xc0 : UInt8)) (as := List.replicate 1048575 0))
      (congrArg (fun n => n + 1) (List.length_replicate (n := 1048575) (a := (0 : UInt8)))))

/-- Unlike the old quadratic VA formula, the raw formula is linear even in
the worst case where every payload byte becomes an immediate-item descriptor. -/
theorem tierCRaw_resource_linear (count : Nat) :
    tierCRawPhysicalCharge (modelContext 0) count + tierCRawStepReserve (modelContext 0) count ≤
        48 * count + 39845888 ∧
      tierCRawVirtualReserve (modelContext 0) count ≤ 2128 * count + 4294967296 := by
  have hp : pageAlignUp (16 * count + 8192) ≤ 16 * count + 8192 + 4095 := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.div_mul_le_self _ _
  simp only [modelContext, coverSize, tierCRawPhysicalCharge, tierCRawStepReserve, tierCRawPeakCount,
    tierCRawVirtualReserve, tierCRawMappedReserve, tierCRawPeakCost, mallocngZeroBudget,
    MallocngBaseOverhead, MallocngLinearFactor, MallocngStepBound, MallocngMinBlockCost,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.add_zero, Nat.max_eq_right (by omega : 0 ≤ 1)]
  omega

/-- The word length wrapper's 1 MiB borrowed slice has 131072 words. Its
linear resource precondition fits 64 MiB physical memory. -/
theorem tierCWordLength_resource_mib :
    8 * 131072 = 1048576 ∧
      TierCRawResourcesFit (modelContext 0) 131072
        { physMemAvail := 67108864 : State } := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  intro a ha
  change (Memory.empty.perm a).mapped = true at ha
  simp [Memory.empty, Memory.perm] at ha

theorem tierCWordLength_resource_linear (words : Nat) :
    tierCRawPhysicalCharge (modelContext 0) words + tierCRawStepReserve (modelContext 0) words ≤
        6 * (8 * words) + 39845888 ∧
      tierCRawVirtualReserve (modelContext 0) words ≤ 266 * (8 * words) + 4294967296 := by
  have hh := tierCRaw_resource_linear words
  constructor <;> omega

/-- Conservative default funding for a three-byte consumed item fits 256 MiB. -/
theorem tierC_prefix_resource_three :
    TierCHeapResourcesFit (modelContext 0) 3 { physMemAvail := 268435456 : State } := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  intro a ha
  change (Memory.empty.perm a).mapped = true at ha
  simp [Memory.empty, Memory.perm] at ha

/-- This prefix produces a nonempty owned output; arbitrary outside bytes
have no effect on the resource index or the successful decoded length. -/
theorem tierC_word_suffix_resources (suffix : List UInt8) :
    tierCDecodeSize (0xc1 :: 0x01 :: suffix) = 2 ∧
      (decodeVecU64Result (0xc1 :: 0x01 :: suffix)).length = 1 ∧
      TierCHeapResourcesFit (modelContext 0) (tierCDecodeSize (0xc1 :: 0x01 :: suffix))
        { physMemAvail := 268435456 : State } := by
  refine ⟨Proofs.tierC_decode_size_word_suffix suffix, Proofs.tierC_decode_word_suffix suffix, ?_⟩
  rw [Proofs.tierC_decode_size_word_suffix]
  exact Proofs.tierCHeapResourcesFit_mono _ 2 3 _ (by decide) tierC_prefix_resource_three

theorem tierC_nested_suffix_resources (suffix : List UInt8) :
    tierCDecodeSize (0xc2 :: 0xc1 :: 0x01 :: suffix) = 3 ∧
      (decodeVecVecU8Result (0xc2 :: 0xc1 :: 0x01 :: suffix)).values.length = 1 ∧
      TierCHeapResourcesFit (modelContext 0) (tierCDecodeSize (0xc2 :: 0xc1 :: 0x01 :: suffix))
        { physMemAvail := 268435456 : State } := by
  refine ⟨Proofs.tierC_decode_size_nested_suffix suffix, Proofs.tierC_decode_nested_suffix suffix, ?_⟩
  rw [Proofs.tierC_decode_size_nested_suffix]
  exact tierC_prefix_resource_three

private theorem prefix_resource_strict_of_size (bytes : List UInt8)
    (hlen : bytes.length = 1048576) (hsize : tierCDecodeSize bytes ≤ 3) :
    bytes.length = 1048576 ∧
      TierCHeapResourcesFit (modelContext 0) (tierCDecodeSize bytes)
        { physMemAvail := 268435456 : State } ∧
      ¬ TierCHeapResourcesFit (modelContext 0) bytes.length
        { physMemAvail := 268435456 : State } := by
  refine ⟨hlen, Proofs.tierCHeapResourcesFit_mono _ _ 3 _ hsize tierC_prefix_resource_three, ?_⟩
  intro hf
  have hh := tierC_resource_limit_exact _ _ _ hf
  omega

/-- A concrete allocating 1 MiB borrowed input is covered by prefix funding,
while its previous whole-input precondition is impossible at any physical size. -/
theorem tierC_prefix_resource_strict :
    let bytes : List UInt8 := 0xc1 :: 0x01 :: List.replicate 1048574 0;
    bytes.length = 1048576 ∧
      TierCHeapResourcesFit (modelContext 0) (tierCDecodeSize bytes)
        { physMemAvail := 268435456 : State } ∧
      ¬ TierCHeapResourcesFit (modelContext 0) bytes.length
        { physMemAvail := 268435456 : State } :=
  prefix_resource_strict_of_size _
    (Eq.trans (List.length_cons (a := (0xc1 : UInt8)) (as := 0x01 :: List.replicate 1048574 0))
      (congrArg (fun n => n + 1)
        (Eq.trans (List.length_cons (a := (0x01 : UInt8)) (as := List.replicate 1048574 0))
          (congrArg (fun n => n + 1) (List.length_replicate (n := 1048574) (a := (0 : UInt8)))))))
    (Nat.le_trans (Nat.le_of_eq (Proofs.tierC_decode_size_word_suffix _)) (by decide))

/-- Append from empty ownership allocates a nonempty result while its
resource reserve stays independent of an arbitrary borrowed suffix. -/
theorem tierC_append_suffix_resources (suffix : List UInt8) :
    tierCDecodeSize (0xc1 :: 0x01 :: suffix) = 2 ∧
      decodeAppendU64 [] (0xc1 :: 0x01 :: suffix) = ⟨[1], 2, 0⟩ ∧
      TierCHeapResourcesFit (modelContext 0) (tierCDecodeSize (0xc1 :: 0x01 :: suffix) + 8 * 0)
        { physMemAvail := 268435456 : State } :=
  ⟨Proofs.tierC_decode_size_word_suffix suffix, Proofs.tierC_decode_append_suffix suffix,
    (tierC_word_suffix_resources suffix).2.2⟩

end CaseStudies.AlloyRlp.ResourceWitnesses
