module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorGeometry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The blank carried blocks use the actual entry block's aligned base. -/
theorem appendAllocator_base_zero_align {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) : (mpl.base 0).toNat % 4 = 0 := by
  have h0 : (0 : Nat) < alloyRlpTierCHeapMultiLib.blocks.length := by decide
  obtain ⟨-, hal4⟩ := (hp.blocks_ok 0 h0).align_pos
  have hba := (hp.blocks_ok 0 h0).base_aligned
  exact Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal4) (Nat.dvd_of_mod_eq_zero hba))

theorem appendAllocator_carried_paired_placeable {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) {i k : Nat} (hi : i < 24)
    (hik : (i, k) ∈ heapAllocatorBlocks) (hidx : heapAllocatorIndex i = some k) :
    (heapAllocatorCarried.blockLib i).text.Placeable
      (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i) := by
  rw [heapAllocatorCarried_blockLib_eq hi hidx]
  have hbase : (mallocngLib.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i).base
      = (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i).base := rfl
  have hrelax : ∀ off,
      (mallocngLib.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i).relax off
        = (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i).relax off :=
    fun _ => rfl
  have hsymNone := heapAllocatorText_lookup_src
    (List.all_eq_true.mp heapAllocator_code_certificates (i, k) hik)
  have hρ : ∀ r ∈ (mallocngLib.blockLib i).text.relocs,
      (mallocngLib.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i).ρ r.sym
        = (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i).ρ r.sym := by
    intro r hr
    exact (heapAllocatorCarried_resolve_eq
      (heapAllocatorCarried_lookup_agree_at hik hr)).symm
  have hext : ∀ e ∈ (mallocngLib.blockLib i).text.externs,
      (mallocngLib.blockLib i).text.code.length
        ≤ ((heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i).ρ e
            - (heapAllocatorCarried.blockPlacement
                (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i).base).toNat := by
    intro e he
    have hExt := (heapAllocator_port_check_spec
      (List.all_eq_true.mp heapAllocator_port_certificates (i, k) hik)).2.1
    rw [hExt] at he
    exact absurd he (by simp)
  exact heapAllocator_placeable_congr hbase hrelax hsymNone hρ hext
    (appendAllocator_stock_placeable hp i k hik)

theorem appendAllocator_carried_memcpy_placeable {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) :
    (heapAllocatorCarried.blockLib 20).text.Placeable
      (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) 20) := by
  rw [heapAllocatorCarried_blockLib_eq (by decide) heapAllocatorIndex_twenty]
  have hbase : (mallocngLib.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) 20).base
      = (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) 20).base := rfl
  have hrelax : ∀ off,
      (mallocngLib.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) 20).relax off
        = (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) 20).relax off :=
    fun _ => rfl
  have hnone : (mallocngLib.blockLib 20).text.relocs = [] := by
    rw [MultiPlacedLib.blockLib_text (by decide)]; exact heapAllocator_memcpy_no_relocs
  have hexts : (mallocngLib.blockLib 20).text.externs = [] := by
    rw [MultiPlacedLib.blockLib_text (by decide)]; exact heapAllocator_memcpy_externs
  have hnil : ∀ r ∈ (mallocngLib.blockLib 20).text.relocs, False := by
    intro r hr; rw [hnone] at hr; exact List.not_mem_nil hr
  have hextnil : ∀ e ∈ (mallocngLib.blockLib 20).text.externs, False := by
    intro e he; rw [hexts] at he; exact List.not_mem_nil he
  refine heapAllocator_placeable_congr hbase hrelax ?_ ?_ ?_
    (appendAllocator_stock_memcpy_placeable hp)
  · intro r hr; exact (hnil r hr).elim
  · intro r hr; exact (hnil r hr).elim
  · intro e he; exact (hextnil e he).elim

theorem appendAllocator_carried_blocks_ok {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) :
    ∀ (i : Nat) (hi : i < heapAllocatorCarried.blocks.length),
      heapAllocatorCarried.blocks[i].Placeable
        (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i) := by
  intro i hi
  have hi24 : i < 24 := by simpa using hi
  rw [← MultiPlacedLib.blockLib_text (lib := heapAllocatorCarried) (i := i) hi]
  cases hidx : heapAllocatorIndex i with
  | none =>
    apply heapAllocatorCarried_blocks_ok_blank' hi24 hidx
    exact appendAllocator_base_zero_align (mpl := mpl) hp
  | some k =>
    by_cases hk41 : k = 41
    · subst hk41
      have hi20 : i = 20 := heapAllocatorCarried_eq_twenty hi24 hidx
      subst hi20
      exact appendAllocator_carried_memcpy_placeable hp
    · have hmem : (i, k) ∈ heapAllocatorBlocks := by
        rcases heapAllocatorIndex_mem_of_lt i k hi24 hidx with h | h
        · exact h
        · have hk : k = 41 := by simp only [Prod.mk.injEq] at h; exact h.2
          exact absurd hk hk41
      exact appendAllocator_carried_paired_placeable hp hi24 hmem hidx

/-! ### `blocks_disjoint`

A placeholder has zero length, so a mixed pair is disjoint as soon as *either* end of the paired
block's extracted range lies on the correct side of `mpl.base 0`. Extracted disjointness against
block `0` supplies exactly that disjunction, and the stock code is no longer than the extracted
partner's, so the stock range sits inside the extracted one.

The three cases are therefore all closed by rewriting the carried bases and lengths to the extracted
ones and finishing with `omega`. -/

def appendAllocatorCarriedIndex (i : Nat) : Nat :=
  let k := (heapAllocatorIndex i).getD 0
  if 41 ≤ k ∧ k ≤ 62 then appendAllocatorIndex k else k

theorem appendAllocator_carried_base (mpl : MultiPlacement) (i : Nat) :
    (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)).base i =
      mpl.base (appendAllocatorCarriedIndex i) := rfl

/-- Finite index/length checks for disjointness, including all three blanks. -/
theorem appendAllocator_carried_index_certificates :
    (List.range 24).all (fun i =>
      decide (appendAllocatorCarriedIndex i < alloyRlpTierCHeapMultiLib.blocks.length ∧
        (heapAllocatorCarried.blockLib i).text.code.length ≤
          (alloyRlpTierCHeapMultiLib.blockLib (appendAllocatorCarriedIndex i)).text.code.length) &&
      (List.range 24).all (fun j => decide (i = j ∨
        appendAllocatorCarriedIndex i ≠ appendAllocatorCarriedIndex j ∨
        ((heapAllocatorCarried.blockLib i).text.code.length = 0 ∧
          (heapAllocatorCarried.blockLib j).text.code.length = 0)))) = true := by decide

/-- The actual Tier C image separates every carried pair. Blank pairs have
zero length; every other pair is bounded by distinct real code ranges. -/
theorem appendAllocator_carried_blocks_disjoint {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) :
    ∀ (i j : Nat) (hi : i < heapAllocatorCarried.blocks.length)
      (hj : j < heapAllocatorCarried.blocks.length), i < j →
      RangesDisjoint
        ((heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)).base i).toNat
        heapAllocatorCarried.blocks[i].code.length
        ((heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)).base j).toNat
        heapAllocatorCarried.blocks[j].code.length := by
  intro i j hi hj hij
  have hi24 : i < 24 := by simpa using hi
  have hj24 : j < 24 := by simpa using hj
  have hc := List.all_eq_true.mp appendAllocator_carried_index_certificates i (List.mem_range.mpr hi24)
  have hd := List.all_eq_true.mp appendAllocator_carried_index_certificates j (List.mem_range.mpr hj24)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc hd
  have he := of_decide_eq_true (List.all_eq_true.mp hc.2 j (List.mem_range.mpr hj24))
  rw [← MultiPlacedLib.blockLib_text hi, ← MultiPlacedLib.blockLib_text hj,
    appendAllocator_carried_base, appendAllocator_carried_base]
  rcases he with he | he | ⟨hzi, hzj⟩
  · omega
  · have hdisj : RangesDisjoint
        (mpl.base (appendAllocatorCarriedIndex i)).toNat
        (alloyRlpTierCHeapMultiLib.blockLib (appendAllocatorCarriedIndex i)).text.code.length
        (mpl.base (appendAllocatorCarriedIndex j)).toNat
        (alloyRlpTierCHeapMultiLib.blockLib (appendAllocatorCarriedIndex j)).text.code.length := by
      by_cases hlt : appendAllocatorCarriedIndex i < appendAllocatorCarriedIndex j
      · rw [MultiPlacedLib.blockLib_text hc.1.1, MultiPlacedLib.blockLib_text hd.1.1]
        exact hp.blocks_disjoint _ _ hc.1.1 hd.1.1 hlt
      · have hlt' : appendAllocatorCarriedIndex j < appendAllocatorCarriedIndex i := by omega
        have ht := hp.blocks_disjoint _ _ hd.1.1 hc.1.1 hlt'
        rw [← MultiPlacedLib.blockLib_text hd.1.1, ← MultiPlacedLib.blockLib_text hc.1.1] at ht
        unfold RangesDisjoint at ht ⊢
        omega
    unfold RangesDisjoint at hdisj ⊢
    omega
  · rw [hzi, hzj]
    unfold RangesDisjoint
    omega

def appendAllocatorDataCheck : Bool :=
  mallocngLib.data.all fun d =>
    match alloyRlpTierCHeapMultiLib.data.find? (fun e => e.sym == heapAllocatorSym d.sym) with
    | none => false
    | some e => decide (d.align ∣ e.align) && decide (e.bytes.length = d.bytes.length) &&
        decide (e.zeroTail = d.zeroTail) && decide (e.relocs = [])

set_option maxRecDepth 400000 in
theorem appendAllocator_data_certificates : appendAllocatorDataCheck = true := by
  decide

/-- The certificate projected at one stock data object: its renamed extraction counterpart, with the
size and alignment relations the transport needs. -/
theorem appendAllocator_data_check_spec {d : SymDataInfo} (hd : d ∈ mallocngLib.data) :
    ∃ e ∈ alloyRlpTierCHeapMultiLib.data, e.sym = heapAllocatorSym d.sym ∧ d.align ∣ e.align ∧
      e.bytes.length = d.bytes.length ∧ e.zeroTail = d.zeroTail ∧ e.relocs = [] := by
  have h := List.all_eq_true.mp appendAllocator_data_certificates d hd
  cases hf : alloyRlpTierCHeapMultiLib.data.find? (fun e => e.sym == heapAllocatorSym d.sym) with
  | none => rw [hf] at h; exact absurd h (by simp)
  | some e =>
    rw [hf, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hdvd, hlen⟩, htail⟩, hrel⟩ := h
    have hsym : e.sym = heapAllocatorSym d.sym := by
      have hp : (e.sym == heapAllocatorSym d.sym) = true :=
        List.find?_some (p := fun e : SymDataInfo => e.sym == heapAllocatorSym d.sym) hf
      simpa only [beq_iff_eq] using hp
    exact ⟨e, List.mem_of_find?_eq_some hf, hsym, of_decide_eq_true hdvd,
      of_decide_eq_true hlen, of_decide_eq_true htail, of_decide_eq_true hrel⟩

/-- The data-side placement uses the actual retained allocator symbols. -/
theorem appendAllocator_data_symbol_certificates :
    mallocngLib.data.all (fun d => appendAllocatorSymbolCheck (heapAllocatorSym d.sym)) = true := by decide

theorem appendAllocator_carried_data_ok {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) :
    ∀ d ∈ heapAllocatorCarried.data,
      lookupBlockSym d.sym heapAllocatorCarried.blocks = none ∧ 0 < d.align ∧
        ((heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)).ρ d.sym).toNat % d.align = 0 ∧
        ((heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)).ρ d.sym).toNat +
          d.bytes.length + d.zeroTail ≤ 2 ^ 64 := by
  intro d hd
  have hd' : d ∈ mallocngLib.data := hd
  obtain ⟨e, he, hsym, hdvd, hlen, htail, -⟩ := appendAllocator_data_check_spec hd'
  obtain ⟨hnoneHeap, halign, hal, hnowrap⟩ := hp.data_ok e he
  have hρ : (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)).ρ d.sym =
      mpl.ρ e.sym := by
    change alloyRlpHeapMultiLib.resolve (appendAllocatorHeapPlacement mpl) (heapAllocatorSym d.sym) = _
    rw [appendAllocator_resolve mpl _
      (List.all_eq_true.mp appendAllocator_data_symbol_certificates d hd')]
    rw [← hsym]
    simp only [MultiPlacedLib.resolve, hnoneHeap]
  have halpos : 0 < d.align := by
    have h : mallocngLib.data.all (fun d => decide (0 < d.align)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h d hd')
  have hnone : lookupBlockSym d.sym heapAllocatorCarried.blocks = none := by
    exact of_decide_eq_true
      (List.all_eq_true.mp heapAllocatorCarried_data_not_carried_block d hd')
  refine ⟨hnone, halpos, ?_, ?_⟩
  · rw [hρ]
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hal))
  · rw [hρ, ← hlen, ← htail]
    exact hnowrap

/-- All carried placement fields follow from the real Tier C placement. -/
theorem appendAllocator_carried_placeable {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) :
    heapAllocatorCarried.Placeable
      (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) where
  blocks_ok := appendAllocator_carried_blocks_ok hp
  blocks_disjoint := appendAllocator_carried_blocks_disjoint hp
  symbols_nodup := heapAllocatorCarried_symbols_nodup
  data_nodup := heapAllocatorCarried_data_nodup
  data_ok := appendAllocator_carried_data_ok hp
  data_relocs_ok := heapAllocatorCarried_data_relocs_ok _

/-- The actual loaded Tier C image loads the entire carried allocator image,
with only the three genuinely absent, empty blocks handled vacuously. -/
theorem appendAllocator_carried_loaded {mpl : MultiPlacement} {m : Memory}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl)
    (hh : alloyRlpTierCHeapMultiLib.CodeLoaded mpl m) :
    heapAllocatorCarried.CodeLoaded
      (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) m := by
  intro i hi
  have hi24 : i < 24 := by simpa using hi
  cases hidx : heapAllocatorIndex i with
  | none =>
    apply heapAllocator_codeLoaded_of_code_nil
    · rw [heapAllocatorCarried_base_blank hidx]
      exact appendAllocator_base_zero_align (mpl := mpl) hp
    · exact heapAllocatorCarried_code_blank hi24 hidx
  | some k =>
    have hiS := heapAllocator_mem_stockIndices hi24 hidx
    exact Program.CodeLoaded.of_base_code (appendAllocator_stock_loaded hh i hiS)
      (heapAllocatorCarried_base_eq (appendAllocatorHeapPlacement mpl) i)
      (heapAllocatorCarried_code_eq_of_mem hi24 hiS)

end CaseStudies.AlloyRlp.Proofs
