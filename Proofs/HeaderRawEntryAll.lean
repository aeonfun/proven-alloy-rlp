module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawEntry
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderShape

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

theorem raw_entry_long_field [RlpRawPlaced] (s0 : State)
    (first : UInt8) (field tail : List UInt8)
    (hw : 1 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 247 + field.length)
    (hz : field.head? ≠ some 0) (hv : 56 ≤ bigEndian field)
    (hf : bigEndian field ≤ tail.length)
    (hb : (first :: (field ++ tail)).length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: (field ++ tail)).length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 408#64) s0
      (inputBytes (s0.readReg64 .x0) (first :: (field ++ tail)) ∗ memRegion (s0.sp - 656#64) 656)
      (fun sf => rawEntryPost s0 sf (first :: (field ++ tail)) (1 + field.length) (bigEndian field)) := by
  cases field with
  | nil =>
    simp at hw
  | cons d0 f1 =>
    cases f1 with
    | nil =>
      exact raw_entry_long_one s0 first d0 tail (by simpa using hp) (by simpa using hz) (by simpa using hv) (by simpa using hf) (by simpa using hb) (by simpa using hx1) hsp hpc hrun
    | cons d1 f2 =>
      cases f2 with
      | nil =>
        exact raw_entry_long_two s0 first d0 d1 tail (by simpa using hp) (by simpa using hz) (by simpa using hv) (by simpa using hf) (by simpa using hb) (by simpa using hx1) hsp hpc hrun
      | cons d2 f3 =>
        cases f3 with
        | nil =>
          exact raw_entry_long_three s0 first d0 d1 d2 tail (by simpa using hp) (by simpa using hz) (by simpa using hv) (by simpa using hf) (by simpa using hb) (by simpa using hx1) hsp hpc hrun
        | cons d3 f4 =>
          cases f4 with
          | nil =>
            exact raw_entry_long_four s0 first d0 d1 d2 d3 tail (by simpa using hp) (by simpa using hz) (by simpa using hv) (by simpa using hf) (by simpa using hb) (by simpa using hx1) hsp hpc hrun
          | cons d4 f5 =>
            cases f5 with
            | nil =>
              exact raw_entry_long_five s0 first d0 d1 d2 d3 d4 tail (by simpa using hp) (by simpa using hz) (by simpa using hv) (by simpa using hf) (by simpa using hb) (by simpa using hx1) hsp hpc hrun
            | cons d5 f6 =>
              cases f6 with
              | nil =>
                exact raw_entry_long_six s0 first d0 d1 d2 d3 d4 d5 tail (by simpa using hp) (by simpa using hz) (by simpa using hv) (by simpa using hf) (by simpa using hb) (by simpa using hx1) hsp hpc hrun
              | cons d6 f7 =>
                cases f7 with
                | nil =>
                  exact raw_entry_long_seven s0 first d0 d1 d2 d3 d4 d5 d6 tail (by simpa using hp) (by simpa using hz) (by simpa using hv) (by simpa using hf) (by simpa using hb) (by simpa using hx1) hsp hpc hrun
                | cons d7 f8 =>
                  cases f8 with
                  | nil =>
                    exact raw_entry_long_eight s0 first d0 d1 d2 d3 d4 d5 d6 d7 tail (by simpa using hp) (by simpa using hz) (by simpa using hv) (by simpa using hf) (by simpa using hb) (by simpa using hx1) hsp hpc hrun
                  | cons d8 f9 =>
                    simp only [List.length_cons] at hw; omega

/-- Every complete nonempty outer list reaches the cache setup, with its
reviewed payload/suffix split and exact saved caller frame. -/
theorem raw_entry_list [RlpRawPlaced] (s0 : State) (bytes : List UInt8)
    (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hn : 0 < header.payloadLength) (hb : bytes.length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 408#64) s0
      (inputBytes (s0.readReg64 .x0) bytes ∗ memRegion (s0.sp - 656#64) 656)
      (fun sf => rawEntryPost s0 sf bytes off header.payloadLength) := by
  have hshape := heapU8ListHeaderShape_of_decode bytes header off ho hl hn
  generalize hnLen : header.payloadLength = len at hshape ⊢
  cases hshape with
  | short first payload suffix hp hn hs =>
    simpa only [hp, Nat.add_sub_cancel_left] using
      raw_entry_short_list s0 first (payload ++ suffix) (by omega)
        (by simp only [hp, List.length_append]; omega) hb hx1 hsp hpc hrun
  | long first field payload suffix hw hp hz hn hs =>
    have hf : bigEndian field ≤ (payload ++ suffix).length := by
      simp only [List.length_append]; omega
    have ht := raw_entry_long_field s0 first field (payload ++ suffix) hw hp hz
      (by omega) hf hb hx1 hsp hpc hrun
    simpa only [← hn] using ht

end CaseStudies.AlloyRlp.Proofs.Raw
