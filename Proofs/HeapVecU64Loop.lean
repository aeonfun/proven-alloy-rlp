module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Item
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Items

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heap_items_empty_success (width : Nat) (bytes : List UInt8)
    (ho : decodeUIntItems width bytes.length bytes = .ok []) : bytes = [] := by
  cases bytes with
  | nil => rfl
  | cons first tail =>
    rw [heap_items_cons] at ho
    cases hd : decodeUInt width (first :: tail) with
    | error e => simp [hd, Except.bind, Bind.bind] at ho
    | ok pair =>
      rcases pair with ⟨value, consumed⟩
      simp only [hd, Except.bind, Bind.bind] at ho
      cases hr : decodeUIntItems width ((first :: tail).drop consumed).length
          ((first :: tail).drop consumed) with
      | error e => simp only [hr, Except.bind, Bind.bind] at ho; cases ho
      | ok values => simp only [hr, Except.bind, Bind.bind] at ho; cases ho

/-- Arbitrary successful u64 payloads execute the real item loop when the
current allocation has enough capacity. All integer widths and any number of
items are covered. Existing initialized words and allocation ownership can be
kept in the separating frame. -/
theorem heapVecU64_loop [RlpHeapPlaced] (bytes : List UInt8) (values : List Nat)
    (p data : BitVec 64) (capacity length : Nat) (s0 : State)
    (ho : decodeUIntItems 8 bytes.length bytes = .ok values)
    (hne : values ≠ []) (hroom : length + values.length ≤ capacity)
    (hcap : 8 * capacity < 2^64) (hb : bytes.length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx24 : s0.readReg64 .x24 = data) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 692#64) s0
      (heapU64LoopLocals s0.sp p data capacity length bytes.length ∗ inputBytes p bytes ∗
        memRegion (data + BitVec.ofNat 64 (8 * length)) (8 * values.length))
      (sepPost (fun sf =>
        sf.readReg64 .x22 = BitVec.ofNat 64 (length + values.length) ∧ heapU64ItemStable s0 sf)
        (heapU64LoopLocals s0.sp (p + BitVec.ofNat 64 bytes.length)
          data capacity (length + values.length) 0 ∗ inputBytes p bytes ∗
          pointsToWords64 (data + BitVec.ofNat 64 (8 * length))
            (values.map (BitVec.ofNat 64)))) := by
  induction values generalizing bytes p length s0 with
  | nil => exact False.elim (hne rfl)
  | cons value values ih =>
    cases bytes with
    | nil => simp [decodeUIntItems] at ho
    | cons first tail =>
      rw [heap_items_cons] at ho
      cases hd : decodeUInt 8 (first :: tail) with
      | error e => simp [hd, Except.bind, Bind.bind] at ho
      | ok pair =>
        rcases pair with ⟨v, consumed⟩
        simp only [hd, Except.bind, Bind.bind] at ho
        cases ht : decodeUIntItems 8 ((first :: tail).drop consumed).length
            ((first :: tail).drop consumed) with
        | error e => simp only [ht, Except.bind, Bind.bind] at ho; cases ho
        | ok vs =>
          simp only [ht, Except.bind, Bind.bind, Except.ok.injEq, List.cons.injEq] at ho
          rcases ho with ⟨hv, hvs⟩
          subst v
          subst vs
          have hp := heap_uint_progress 8 (first :: tail) value consumed hd
          have hcap' : capacity < 2^64 := by omega
          have hroom' : length < capacity := by simp only [List.length_cons] at hroom; omega
          have htailroom : length + 1 + values.length ≤ capacity := by
            simp only [List.length_cons] at hroom; omega
          have hsplit : 8 * (value :: values).length = 8 + 8 * values.length := by
            simp only [List.length_cons]; omega
          wp_conv_pre => rw [hsplit, memRegion_split _ 8 (8 * values.length) (by
            simp only [List.length_cons] at hroom; omega)]
          refine SepWP.bind_sepPost
            (heapVecU64_item_of_decode s0 first tail value consumed p data capacity length
              hd hroom' hcap' hb hpc hrun hsp hx8 hx22 hx24)
            (F := memRegion (data + BitVec.ofNat 64 (8 * length) + 8#64)
              (8 * values.length)) (by sep_frame) ?_
          intro sm hpcm hrunm hm
          rcases hm with ⟨h8m, h22m, hstable⟩
          have hspm := hstable.1
          have h24m : sm.readReg64 .x24 = data :=
            hstable.2.2.2.2.2.2.2.2.1.trans hx24
          by_cases hvalues : values = []
          · subst values
            have hrest := heap_items_empty_success 8 ((first :: tail).drop consumed) ht
            have hconsumed : consumed = (first :: tail).length := by
              have he := congrArg List.length hrest
              simp only [List.length_drop, List.length_nil] at he
              omega
            simp only [hrest, List.length_nil, ↓reduceIte] at hpcm
            rcases hstable with ⟨hsm, h0, h1, h2, h19, h20, h21, h23, h24,
              h26, h27, h28, hfp, hlr, hv, hproc⟩
            unfold MallocngProcPreserved at hproc
            simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
              pointsToWords64_cons, pointsToWords64_nil, Nat.mul_zero, memRegion_zero, sepConj_emp,
              hconsumed, hrest, hsm]
            wp_done
          · have hrestnz : ((first :: tail).drop consumed).length ≠ 0 := by
              intro he
              have hn := List.eq_nil_of_length_eq_zero he
              rw [hn] at ht
              simp only [decodeUIntItems, Except.ok.injEq] at ht
              exact hvalues ht.symm
            simp only [hrestnz, ↓reduceIte] at hpcm
            have hdata : data + BitVec.ofNat 64 (8 * length) + 8#64 =
                data + BitVec.ofNat 64 (8 * (length + 1)) := by bv_arith
            have hinput : inputBytes p (first :: tail) =
                inputBytes p ((first :: tail).take consumed) ∗
                inputBytes (p + BitVec.ofNat 64 consumed) ((first :: tail).drop consumed) := by
              calc
                inputBytes p (first :: tail) = inputBytes p
                    (((first :: tail).take consumed) ++ (first :: tail).drop consumed) := by
                  rw [List.take_append_drop]
                _ = _ := by
                  simp only [inputBytes, List.map_append, pointsToBytesRO_append,
                    List.length_map, List.length_take, Nat.min_eq_left hp.2.1]
            refine SepWP.done_sepPost
              (ih ((first :: tail).drop consumed) (p + BitVec.ofNat 64 consumed) (length + 1) sm
                ht hvalues htailroom (by simp only [List.length_drop, List.length_cons] at *; omega)
                hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
                h8m h22m h24m)
              (F := inputBytes p ((first :: tail).take consumed) ∗
                ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ BitVec.ofNat 64 value))
              (by rw [hspm, hinput, hdata]; sep_frame) ?_ ?_
            · intro sf _ _ hf
              exact ⟨by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hf.1,
                heapU64ItemStable_trans hstable hf.2⟩
            · have hcursor : p + BitVec.ofNat 64 consumed +
                  BitVec.ofNat 64 ((first :: tail).drop consumed).length =
                    p + BitVec.ofNat 64 (first :: tail).length := by
                simp only [List.length_drop]
                bv_arith
              rw [hspm, hcursor, hinput]
              simp only [List.length_cons, List.map_cons, pointsToWords64_cons]
              rw [show length + 1 + values.length = length + (values.length + 1) by omega,
                hdata]
              sep_entail

end CaseStudies.AlloyRlp.Proofs
