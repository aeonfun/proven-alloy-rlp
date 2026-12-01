module

public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderShortModel
public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderLongModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Every malformed or non-list child header, for arbitrary input bytes,
runs the actual allocation-free Rust header path and complete ABI return.
The reviewed model determines the error; undefined Result and cursor bytes
are retained as owned scratch rather than assigned fabricated values. -/
theorem pure_nestedChild_header_noalloc [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (e : DecodeError) (he : decodeBytesList bytes = .error e)
    (p out slice : BitVec 64) (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length))
      (nestedChildHeaderErrorPost s0 bytes p out slice e.code) := by
  cases bytes with
  | nil =>
    have hc := nestedChild_header_model_code [] e 1 he (by decide)
    exact pure_nestedChild_header_error_index s0 [] p out slice e.code 2 (by decide)
      (by simpa only [hc] using (show heapU8ErrorCode 2 = 1 from rfl))
      (pure_nestedChild_header_empty s0 p out slice hpc hrun hsp hx0 hx1)
  | cons first tail =>
    by_cases hs : first.toNat ≤ 183
    · exact pure_nestedChild_header_short_error s0 first tail e he hs
        p out slice hb hpc hrun hsp hx0 hx1
    · by_cases hl : 192 ≤ first.toNat ∧ first.toNat ≤ 247
      · have ht : tail.length < first.toNat - 192 := by
          by_cases ht : tail.length < first.toNat - 192
          · exact ht
          · have hf : 1 + (first.toNat - 192) ≤ tail.length + 1 := by omega
            have ho : decodeHeader (first :: tail) = .ok (⟨true, first.toNat - 192⟩, 1) := by
              simp [decodeHeader, show ¬first.toNat < 128 by omega, hs, hl, explicitHeader, hf]
            simp [decodeBytesList, decodeBytes, ho, Except.mapError, Except.bind, Bind.bind] at he
        have hc := nestedChild_header_model_code (first :: tail) e 1 he
          (heapVecU8_shortList_truncated_model first tail hl ht)
        exact pure_nestedChild_header_error_index s0 (first :: tail) p out slice e.code 2 (by decide)
          (by simpa only [hc] using (show heapU8ErrorCode 2 = 1 from rfl))
          (pure_nestedChild_header_short_list_truncated s0 first tail hl ht
            p out slice hb hpc hrun hsp hx0 hx1)
      · have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
        have hheader : HeapVecU8HeaderOnly (first :: tail) := by
          intro header off ho hlist
          simp [decodeBytesList, decodeBytes, ho, hlist, Except.mapError, Except.bind, Bind.bind] at he
        have hr := pure_nestedChild_header_long_noalloc s0 first tail hp
          (heapVecU8_headerOnly_long first tail hp hheader) p out slice hb hpc hrun hsp hx0 hx1
        simpa only [nestedChild_header_error_model (first :: tail) e he] using hr

end CaseStudies.AlloyRlp.Proofs
