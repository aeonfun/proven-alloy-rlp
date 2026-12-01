module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Loop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem heap_u8_success_wire (bytes : List UInt8) (value consumed : Nat)
    (ho : decodeUInt 1 bytes = .ok (value, consumed)) :
    ∃ byte : UInt8, byte.toNat = value ∧ consumed = (heapU8Wire byte).length ∧
      bytes = heapU8Wire byte ++ bytes.drop consumed := by
  by_cases hf : U8Fallback bytes
  · obtain ⟨⟨e, he, _⟩, _⟩ := u8_fallback_model bytes hf
    change decodeUInt 1 bytes = .error e at he
    rw [he] at ho
    contradiction
  · cases bytes with
    | nil => exact False.elim (hf trivial)
    | cons first tail =>
      have hnf : ¬ (130 ≤ first.toNat ∨ first.toNat = 129 ∧ tail = []) := hf
      have hb : first.toNat < 256 := first.toBitVec.isLt
      by_cases hl : first.toNat < 128
      · by_cases hz : first.toNat = 0
        · have he : first = 0 := UInt8.toNat_inj.mp hz
          subst first
          simp [decodeUInt, decodeBytes, decodeHeader,
            Except.mapError, Except.bind, Bind.bind] at ho
        · have hd := heapU8Wire_decode first tail
          simp only [heapU8Wire, hz, hl, ↓reduceIte, List.cons_append,
            List.nil_append, List.length_cons, List.length_nil] at hd
          rw [hd] at ho
          simp only [Except.ok.injEq, Prod.mk.injEq] at ho
          rcases ho with ⟨rfl, rfl⟩
          exact ⟨first, rfl, by simp [heapU8Wire, hz, hl], by simp [heapU8Wire, hz, hl]⟩
      · by_cases hz : first.toNat = 128
        · have he : first = 128 := UInt8.toNat_inj.mp hz
          subst first
          have hd := heapU8Wire_decode 0 tail
          simp only [heapU8Wire, UInt8.toNat_ofNat, Nat.zero_mod, ↓reduceIte,
            List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hd
          rw [hd] at ho
          simp only [Except.ok.injEq, Prod.mk.injEq] at ho
          rcases ho with ⟨rfl, rfl⟩
          exact ⟨0, rfl, rfl, rfl⟩
        · have h129 : first.toNat = 129 := by omega
          have he : first = 129 := UInt8.toNat_inj.mp h129
          subst first
          cases tail with
          | nil => exact False.elim (hnf (Or.inr ⟨rfl, rfl⟩))
          | cons second rest =>
            by_cases hs : second.toNat < 128
            · simp [decodeUInt, decodeBytes, decodeHeader, hs,
                Except.mapError, Except.bind, Bind.bind] at ho
            · have hnz : second.toNat ≠ 0 := by omega
              have hd := heapU8Wire_decode second rest
              simp only [heapU8Wire, hnz, hs, ↓reduceIte, List.cons_append,
                List.nil_append, List.length_cons, List.length_nil] at hd
              rw [hd] at ho
              simp only [Except.ok.injEq, Prod.mk.injEq] at ho
              rcases ho with ⟨rfl, rfl⟩
              exact ⟨second, rfl, by simp [heapU8Wire, hnz, hs],
                by simp [heapU8Wire, hnz, hs]⟩

theorem heap_u8_items_success_wire (fuel : Nat) (bytes : List UInt8) (values : List Nat)
    (ho : decodeUIntItems 1 fuel bytes = .ok values) :
    ∃ decoded : List UInt8,
      values = decoded.map UInt8.toNat ∧ bytes = heapU8WireList decoded := by
  induction fuel generalizing bytes values with
  | zero =>
    cases bytes <;> simp [decodeUIntItems] at ho
    subst values
    exact ⟨[], rfl, rfl⟩
  | succ fuel ih =>
    cases bytes with
    | nil =>
      simp only [decodeUIntItems, Except.ok.injEq] at ho
      subst values
      exact ⟨[], rfl, rfl⟩
    | cons first tail =>
      simp only [decodeUIntItems] at ho
      cases hd : decodeUInt 1 (first :: tail) with
      | error e => simp [hd, Except.bind, Bind.bind] at ho
      | ok result =>
        rcases result with ⟨value, consumed⟩
        simp only [hd, Except.bind, Bind.bind] at ho
        cases hr : decodeUIntItems 1 fuel ((first :: tail).drop consumed) with
        | error e => simp [hr] at ho
        | ok rest =>
          simp only [hr, Except.ok.injEq] at ho
          subst values
          obtain ⟨byte, hv, hc, hbytes⟩ := heap_u8_success_wire (first :: tail) value consumed hd
          obtain ⟨decoded, hvalues, htail⟩ := ih _ rest hr
          refine ⟨byte :: decoded, ?_, ?_⟩
          · simp only [List.map_cons, hv, hvalues]
          · simpa only [heapU8WireList_cons, htail] using hbytes

/-- Success in the reviewed model determines the entire canonical payload.
Thus the machine loop need not ask its callers for a separately encoded input. -/
theorem heap_u8_items_canonical (bytes values : List UInt8)
    (ho : decodeUIntItems 1 bytes.length bytes = .ok (values.map UInt8.toNat)) :
    bytes = heapU8WireList values := by
  obtain ⟨decoded, hv, hb⟩ := heap_u8_items_success_wire bytes.length bytes _ ho
  have hround (xs : List UInt8) : (xs.map UInt8.toNat).map UInt8.ofNat = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, UInt8.ofNat_toNat, ih]
  have he := congrArg (List.map UInt8.ofNat) hv
  have hvalues : values = decoded := (hround values).symm.trans (he.trans (hround decoded))
  simpa only [hvalues] using hb

theorem heapVecU8_loop_of_decode [RlpHeapPlaced] (bytes values : List UInt8)
    (p data : BitVec 64) (capacity length : Nat) (s0 : State)
    (ho : decodeUIntItems 1 bytes.length bytes = .ok (values.map UInt8.toNat))
    (hne : values ≠ []) (hroom : length + values.length ≤ capacity)
    (hcap : capacity < 2^64) (hb : bytes.length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 length) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 576#64) s0
      (heapU8LoopLocals s0.sp p data capacity length bytes.length ∗
        pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 length) values.length)
      (sepPost (fun sf =>
        sf.readReg64 .x21 = BitVec.ofNat 64 (length + values.length) ∧ heapU8ItemStable s0 sf)
        (heapU8LoopLocals s0.sp (p + BitVec.ofNat 64 bytes.length)
          data capacity (length + values.length) 0 ∗
          pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
          pointsToBytes (data + BitVec.ofNat 64 length) (values.map UInt8.toBitVec))) := by
  have he := heap_u8_items_canonical bytes values ho
  subst bytes
  exact heapVecU8_loop values p data capacity length s0 hne hroom hcap hb hpc hrun hsp hcl hx8 hx21

end CaseStudies.AlloyRlp.Proofs
