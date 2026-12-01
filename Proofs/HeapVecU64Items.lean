module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadOne
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadTwo
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadThree
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadFour
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadFive
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadSix
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadSeven
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadEight
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64ScalarModel
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64OneItem

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every successful u64 item follows a proved inline machine path. This
classification is derived from the reviewed decoder result, with no wire-shape
premise or numerical restriction on the decoded u64. -/
theorem heapVecU64_inline_of_decode [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (value consumed : Nat)
    (p data : BitVec 64) (capacity length : Nat)
    (ho : decodeUInt 8 (first :: tail) = .ok (value, consumed))
    (hroom : length < capacity) (hcap : capacity < 2^64)
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 400#64) s0
      (heapU64LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail))
      (sepPost (fun sf =>
        sf.readReg64 .x25 = BitVec.ofNat 64 value ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧ heapU64ItemStable s0 sf)
        (heapU64LoopLocals s0.sp (p + BitVec.ofNat 64 consumed) data capacity length
          ((first :: tail).drop consumed).length ∗ inputBytes p (first :: tail))) := by
  have hfast := heapU64_success_not_fallback (first :: tail) value consumed ho
  have hsmall : first.toNat ≤ 136 := by unfold ScalarFallback at hfast; omega
  have hfit (hlo : 129 ≤ first.toNat) : first.toNat - 128 ≤ tail.length := by
    unfold ScalarFallback at hfast
    omega
  by_cases hlit : first.toNat < 128
  · by_cases hz : first = 0
    · subst first
      simp [decodeUInt, decodeBytes, decodeHeader, bigEndian,
        Except.mapError, Except.bind, Bind.bind] at ho
    · have hn : 0 < first.toNat := by
        have hne : first.toNat ≠ 0 := fun he => hz (UInt8.toNat_inj.mp he)
        omega
      have hd := heapU64_inline_one_model first tail ⟨hn, by omega⟩
      rw [hd] at ho
      simp only [Except.ok.injEq, Prod.mk.injEq] at ho
      rcases ho with ⟨rfl, rfl⟩
      simpa only [List.drop_succ_cons, List.drop_zero] using
        heapVecU64_inline_one s0 first tail p data capacity length ⟨hn, by omega⟩
          hroom hcap hb hpc hrun hsp hx8 hx22
  · have hcases : first.toNat = 128 ∨ first.toNat = 129 ∨ first.toNat = 130 ∨
        first.toNat = 131 ∨ first.toNat = 132 ∨ first.toNat = 133 ∨
        first.toNat = 134 ∨ first.toNat = 135 ∨ first.toNat = 136 := by omega
    rcases hcases with h80 | h81 | h82 | h83 | h84 | h85 | h86 | h87 | h88
    · have he : first = 128 := UInt8.toNat_inj.mp h80
      subst first
      have hd := heapU64_inline_one_model 128 tail (by decide)
      rw [hd] at ho
      simp only [Except.ok.injEq, Prod.mk.injEq] at ho
      rcases ho with ⟨rfl, rfl⟩
      simpa only [List.drop_succ_cons, List.drop_zero] using
        heapVecU64_inline_one s0 128 tail p data capacity length (by decide)
          hroom hcap hb hpc hrun hsp hx8 hx22
    · have he : first = 129 := UInt8.toNat_inj.mp h81
      subst first
      have htail : 1 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons d0 rest =>
        have hc : 128 ≤ d0.toNat := by
          by_cases hs : d0.toNat < 128
          · simp [decodeUInt, decodeBytes, decodeHeader, hs,
              Except.mapError, Except.bind, Bind.bind] at ho
          · omega
        have hz : d0 ≠ 0 := by intro he; subst d0; simp at hc
        have hd := heapU64_payload_model 129 [d0] rest (by simp) rfl
          (by simpa using hz) (by
            intro b he
            have heq := (List.cons.inj he).1
            subst b
            exact hc)
        simp only [List.cons_append, List.nil_append] at hd
        rw [hd] at ho
        simp only [Except.ok.injEq, Prod.mk.injEq] at ho
        rcases ho with ⟨rfl, rfl⟩
        simpa only [List.drop_succ_cons, List.drop_zero, List.length_cons,
          List.length_nil, Nat.reduceAdd] using
          heapVecU64_inline_payload_one s0 d0 rest p data capacity length
            hc hroom hcap hb hpc hrun hsp hx8 hx22
    · have he : first = 130 := UInt8.toNat_inj.mp h82
      subst first
      have htail : 2 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons d0 rest =>
        cases rest with
        | nil => simp at htail
        | cons d1 rest =>
          have hz : d0 ≠ 0 := by
            intro he
            subst d0
            have herr := heapU64_payload_leading_zero 130 [0, d1] rest
              (by simp) rfl rfl
            simp only [List.cons_append, List.nil_append] at herr
            rw [herr] at ho
            cases ho
          have hd := heapU64_payload_model 130 [d0, d1] rest (by simp) rfl
            (by simpa using hz) (by
              intro b he
              have hlen := congrArg List.length he
              simp at hlen)
          simp only [List.cons_append, List.nil_append] at hd
          rw [hd] at ho
          simp only [Except.ok.injEq, Prod.mk.injEq] at ho
          rcases ho with ⟨rfl, rfl⟩
          simpa only [List.drop_succ_cons, List.drop_zero, List.length_cons,
            List.length_nil, Nat.reduceAdd] using
            heapVecU64_inline_payload_two s0 d0 d1 rest p data capacity length
              hz hroom hcap hb hpc hrun hsp hx8 hx22
    · have he : first = 131 := UInt8.toNat_inj.mp h83
      subst first
      have htail : 3 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons d0 rest =>
        cases rest with
        | nil => simp at htail
        | cons d1 rest =>
          cases rest with
          | nil => simp at htail
          | cons d2 rest =>
            have hz : d0 ≠ 0 := by
              intro he
              subst d0
              have herr := heapU64_payload_leading_zero 131 [0, d1, d2] rest
                (by simp) rfl rfl
              simp only [List.cons_append, List.nil_append] at herr
              rw [herr] at ho
              cases ho
            have hd := heapU64_payload_model 131 [d0, d1, d2] rest (by simp) rfl
              (by simpa using hz) (by
                intro b he
                have hlen := congrArg List.length he
                simp at hlen)
            simp only [List.cons_append, List.nil_append] at hd
            rw [hd] at ho
            simp only [Except.ok.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨rfl, rfl⟩
            simpa only [List.drop_succ_cons, List.drop_zero, List.length_cons,
              List.length_nil, Nat.reduceAdd] using
              heapVecU64_inline_payload_three s0 d0 d1 d2 rest p data capacity length
                hz hroom hcap hb hpc hrun hsp hx8 hx22
    · have he : first = 132 := UInt8.toNat_inj.mp h84
      subst first
      have htail : 4 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons d0 rest =>
        cases rest with
        | nil => simp at htail
        | cons d1 rest =>
          cases rest with
          | nil => simp at htail
          | cons d2 rest =>
            cases rest with
            | nil => simp at htail
            | cons d3 rest =>
              have hz : d0 ≠ 0 := by
                intro he
                subst d0
                have herr := heapU64_payload_leading_zero 132 [0, d1, d2, d3] rest
                  (by simp) rfl rfl
                simp only [List.cons_append, List.nil_append] at herr
                rw [herr] at ho
                cases ho
              have hd := heapU64_payload_model 132 [d0, d1, d2, d3] rest (by simp) rfl
                (by simpa using hz) (by
                  intro b he
                  have hlen := congrArg List.length he
                  simp at hlen)
              simp only [List.cons_append, List.nil_append] at hd
              rw [hd] at ho
              simp only [Except.ok.injEq, Prod.mk.injEq] at ho
              rcases ho with ⟨rfl, rfl⟩
              simpa only [List.drop_succ_cons, List.drop_zero, List.length_cons,
                List.length_nil, Nat.reduceAdd] using
                heapVecU64_inline_payload_four s0 d0 d1 d2 d3 rest p data capacity length
                  hz hroom hcap hb hpc hrun hsp hx8 hx22
    · have he : first = 133 := UInt8.toNat_inj.mp h85
      subst first
      have htail : 5 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons d0 rest =>
        cases rest with
        | nil => simp at htail
        | cons d1 rest =>
          cases rest with
          | nil => simp at htail
          | cons d2 rest =>
            cases rest with
            | nil => simp at htail
            | cons d3 rest =>
              cases rest with
              | nil => simp at htail
              | cons d4 rest =>
                have hz : d0 ≠ 0 := by
                  intro he
                  subst d0
                  have herr := heapU64_payload_leading_zero 133 [0, d1, d2, d3, d4] rest
                    (by simp) rfl rfl
                  simp only [List.cons_append, List.nil_append] at herr
                  rw [herr] at ho
                  cases ho
                have hd := heapU64_payload_model 133 [d0, d1, d2, d3, d4] rest (by simp) rfl
                  (by simpa using hz) (by
                    intro b he
                    have hlen := congrArg List.length he
                    simp at hlen)
                simp only [List.cons_append, List.nil_append] at hd
                rw [hd] at ho
                simp only [Except.ok.injEq, Prod.mk.injEq] at ho
                rcases ho with ⟨rfl, rfl⟩
                simpa only [List.drop_succ_cons, List.drop_zero, List.length_cons,
                  List.length_nil, Nat.reduceAdd] using
                  heapVecU64_inline_payload_five s0 d0 d1 d2 d3 d4 rest p data capacity length
                    hz hroom hcap hb hpc hrun hsp hx8 hx22
    · have he : first = 134 := UInt8.toNat_inj.mp h86
      subst first
      have htail : 6 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons d0 rest =>
        cases rest with
        | nil => simp at htail
        | cons d1 rest =>
          cases rest with
          | nil => simp at htail
          | cons d2 rest =>
            cases rest with
            | nil => simp at htail
            | cons d3 rest =>
              cases rest with
              | nil => simp at htail
              | cons d4 rest =>
                cases rest with
                | nil => simp at htail
                | cons d5 rest =>
                  have hz : d0 ≠ 0 := by
                    intro he
                    subst d0
                    have herr := heapU64_payload_leading_zero 134 [0, d1, d2, d3, d4, d5] rest
                      (by simp) rfl rfl
                    simp only [List.cons_append, List.nil_append] at herr
                    rw [herr] at ho
                    cases ho
                  have hd := heapU64_payload_model 134 [d0, d1, d2, d3, d4, d5] rest (by simp) rfl
                    (by simpa using hz) (by
                      intro b he
                      have hlen := congrArg List.length he
                      simp at hlen)
                  simp only [List.cons_append, List.nil_append] at hd
                  rw [hd] at ho
                  simp only [Except.ok.injEq, Prod.mk.injEq] at ho
                  rcases ho with ⟨rfl, rfl⟩
                  simpa only [List.drop_succ_cons, List.drop_zero, List.length_cons,
                    List.length_nil, Nat.reduceAdd] using
                    heapVecU64_inline_payload_six s0 d0 d1 d2 d3 d4 d5 rest p data capacity length
                      hz hroom hcap hb hpc hrun hsp hx8 hx22
    · have he : first = 135 := UInt8.toNat_inj.mp h87
      subst first
      have htail : 7 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons d0 rest =>
        cases rest with
        | nil => simp at htail
        | cons d1 rest =>
          cases rest with
          | nil => simp at htail
          | cons d2 rest =>
            cases rest with
            | nil => simp at htail
            | cons d3 rest =>
              cases rest with
              | nil => simp at htail
              | cons d4 rest =>
                cases rest with
                | nil => simp at htail
                | cons d5 rest =>
                  cases rest with
                  | nil => simp at htail
                  | cons d6 rest =>
                    have hz : d0 ≠ 0 := by
                      intro he
                      subst d0
                      have herr := heapU64_payload_leading_zero 135 [0, d1, d2, d3, d4, d5, d6] rest
                        (by simp) rfl rfl
                      simp only [List.cons_append, List.nil_append] at herr
                      rw [herr] at ho
                      cases ho
                    have hd := heapU64_payload_model 135 [d0, d1, d2, d3, d4, d5, d6] rest (by simp) rfl
                      (by simpa using hz) (by
                        intro b he
                        have hlen := congrArg List.length he
                        simp at hlen)
                    simp only [List.cons_append, List.nil_append] at hd
                    rw [hd] at ho
                    simp only [Except.ok.injEq, Prod.mk.injEq] at ho
                    rcases ho with ⟨rfl, rfl⟩
                    simpa only [List.drop_succ_cons, List.drop_zero, List.length_cons,
                      List.length_nil, Nat.reduceAdd] using
                      heapVecU64_inline_payload_seven s0 d0 d1 d2 d3 d4 d5 d6 rest p data capacity length
                        hz hroom hcap hb hpc hrun hsp hx8 hx22
    · have he : first = 136 := UInt8.toNat_inj.mp h88
      subst first
      have htail : 8 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons d0 rest =>
        cases rest with
        | nil => simp at htail
        | cons d1 rest =>
          cases rest with
          | nil => simp at htail
          | cons d2 rest =>
            cases rest with
            | nil => simp at htail
            | cons d3 rest =>
              cases rest with
              | nil => simp at htail
              | cons d4 rest =>
                cases rest with
                | nil => simp at htail
                | cons d5 rest =>
                  cases rest with
                  | nil => simp at htail
                  | cons d6 rest =>
                    cases rest with
                    | nil => simp at htail
                    | cons d7 rest =>
                      have hz : d0 ≠ 0 := by
                        intro he
                        subst d0
                        have herr := heapU64_payload_leading_zero 136 [0, d1, d2, d3, d4, d5, d6, d7] rest
                          (by simp) rfl rfl
                        simp only [List.cons_append, List.nil_append] at herr
                        rw [herr] at ho
                        cases ho
                      have hd := heapU64_payload_model 136 [d0, d1, d2, d3, d4, d5, d6, d7] rest (by simp) rfl
                        (by simpa using hz) (by
                          intro b he
                          have hlen := congrArg List.length he
                          simp at hlen)
                      simp only [List.cons_append, List.nil_append] at hd
                      rw [hd] at ho
                      simp only [Except.ok.injEq, Prod.mk.injEq] at ho
                      rcases ho with ⟨rfl, rfl⟩
                      simpa only [List.drop_succ_cons, List.drop_zero, List.length_cons,
                        List.length_nil, Nat.reduceAdd] using
                        heapVecU64_inline_payload_eight s0 d0 d1 d2 d3 d4 d5 d6 d7 rest p data capacity length
                          hz hroom hcap hb hpc hrun hsp hx8 hx22

end CaseStudies.AlloyRlp.Proofs
