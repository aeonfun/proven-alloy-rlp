module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorSparsePlaceable
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorPortStatic
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorLink
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTransport

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000

/-! ## A whole-library witness for the carried sub-library

`HeapAllocatorSparsePlaceable` built `heapAllocatorCarried` — the stock block table with the three
absent blocks (`2` `calloc`, `10` `__malloc_allzerop`, `21` `memset`) replaced by an empty
placeholder — and closed its static fields, the blank-block and `memcpy` cases of `blocks_ok`, the
data-side shape lemmas, and the index-map bookkeeping. It also recorded that the *paired* case
cannot be transported by congruence **from the sparse view's symbol map**, because the carried
library resolves a fall-through relocation symbol through the original name while the sparse view
resolves it through the extracted (renamed) one.

That negative result compares two different `ρ` functions. It does not obstruct the transport the
port needs, which goes through the *stock* per-block witness already proved in `HeapAllocatorLink`:
`base` and `relax` agree definitionally, and the carried and stock block tables agree on
`lookupBlockSym` at every relocation symbol of every pair
(`heapAllocatorCarried_lookup_agree_at`, a `decide` fact about the real tables), which is exactly the
hypothesis `heapAllocator_placeable_congr` wants. So this module closes the remaining geometric
fields of the carried library's whole-library `Placeable`:

* `blocks_ok` — paired indices through the congruence lemma from
  `heapAllocator_sparse_placeable`, carried index `20` (`memcpy`) likewise from
  `heapAllocator_sparse_memcpy_placeable` (its `ρ` hypothesis is vacuous: `memcpy` has no
  relocations), and the three blanked indices from `heapAllocatorCarried_blocks_ok_blank`;
* `blocks_disjoint` — paired/paired from the extracted library's own disjointness, and every mixed
  case from the extracted disjointness of extracted block `0` against the paired partner, since a
  placeholder has zero length and the sparse view puts it at `mpl.base 0`.

Nothing here assumes allocator behaviour, a hook, or an extra placement precondition: the only
hypothesis is the extracted library's own `Placeable`, which is exactly `RlpHeapPlaced`. -/

/-! ### Bridging `blockLib` and the block table

`MultiPlacedLib.blockLib i` reads its block with `getD`, so the two are linked by the existing
`blockLib_text` lemma. The three lemmas below are the only places the bridge is used. -/

/-- The carried library's block at index `i`, unfolded to the `if` its definition uses. This is the
form in which the three `blocks_ok` cases can be separated. -/
theorem heapAllocatorCarried_blockLib_text (i : Nat) (hi : i < 24) :
    (heapAllocatorCarried.blockLib i).text =
      (if heapAllocatorIndex i = none then heapAllocatorBlankBlock
       else mallocngLib.blocks.getD i heapAllocatorBlankBlock) := by
  simp only [MultiPlacedLib.blockLib]
  rw [Arm64.Obj.Interned.getD_of_lt (by simpa using hi)]
  exact heapAllocatorCarried_blocks i hi

/-- The carried library's block `i` *is* the stock library's block `i` at a paired index. -/
theorem heapAllocatorCarried_blockLib_eq {i k : Nat} (hi : i < 24)
    (hidx : heapAllocatorIndex i = some k) :
    (heapAllocatorCarried.blockLib i).text = (mallocngLib.blockLib i).text := by
  rw [heapAllocatorCarried_blockLib_text i hi, ite_eq_right (by rw [hidx]; simp),
    Arm64.Obj.Interned.getD_of_lt (by simpa using hi)]
  exact (MultiPlacedLib.blockLib_text (lib := mallocngLib) (i := i) (by simpa using hi)).symm

/-- The carried library's block `i` is the empty placeholder at a blanked index. -/
theorem heapAllocatorCarried_blockLib_blank {i : Nat} (hi : i < 24)
    (hidx : heapAllocatorIndex i = none) :
    (heapAllocatorCarried.blockLib i).text = heapAllocatorBlankBlock := by
  rw [heapAllocatorCarried_blockLib_text i hi, ite_eq_left hidx]

/-- `resolve` reads the block table only through `lookupBlockSym` at its own symbol, so agreement of
the two tables at `s` makes the two resolutions coincide. -/
theorem heapAllocatorCarried_resolve_eq {mpl : MultiPlacement} {s : String}
    (h : lookupBlockSym s heapAllocatorCarried.blocks = lookupBlockSym s mallocngLib.blocks) :
    heapAllocatorCarried.resolve mpl s = mallocngLib.resolve mpl s := by
  simp only [MultiPlacedLib.resolve, h]

/-- Extracted block `0` is 4-aligned, so the sparse fallback address is a legal base for the empty
placeholder. -/
theorem heapAllocator_base_zero_align {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) : (mpl.base 0).toNat % 4 = 0 := by
  have h0 : (0 : Nat) < alloyRlpHeapMultiLib.blocks.length := by decide
  obtain ⟨-, hal4⟩ := (hp.blocks_ok 0 h0).align_pos
  have hba : (mpl.base 0).toNat % (alloyRlpHeapMultiLib.blocks[0]'h0).align = 0 :=
    (hp.blocks_ok 0 h0).base_aligned
  exact Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal4) (Nat.dvd_of_mod_eq_zero hba))

/-! ### Index bookkeeping

`blocks_ok` and `blocks_disjoint` split the 24 carried indices by `heapAllocatorIndex`, so the facts
they need about that map are collected here. -/

/-- Every defined image is a real extracted block index. -/
theorem heapAllocator_index_heap_bound {i k : Nat} (hi : i < 24)
    (h : heapAllocatorIndex i = some k) : k < alloyRlpHeapMultiLib.blocks.length := by
  rcases heapAllocatorIndex_mem_of_lt i k hi h with hmem | heq
  · exact (of_decide_eq_true (List.all_eq_true.mp heapAllocator_block_bounds (i, k) hmem)).2
  · have hk : k = 41 := by simp only [Prod.mk.injEq] at heq; exact heq.2
    subst hk
    decide

/-- Every defined image is positive: the paired partners start at extracted block `41`, so no
carried index is sent to the extracted library's block `0`. That is what lets a mixed
`blocks_disjoint` case compare against block `0` without meeting the block itself. -/
theorem heapAllocator_index_pos {i k : Nat} (hi : i < 24) (h : heapAllocatorIndex i = some k) :
    0 < k := by
  rcases heapAllocatorIndex_mem_of_lt i k hi h with hmem | heq
  · have hc : heapAllocatorBlocks.all (fun p => decide (0 < p.2)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hc (i, k) hmem)
  · have hk : k = 41 := by simp only [Prod.mk.injEq] at heq; exact heq.2
    subst hk
    decide

/-- A defined carried index is in `heapAllocatorStockIndices`, the list
`heapAllocator_sparse_blocks_disjoint` is stated over. -/
theorem heapAllocator_mem_stockIndices {i k : Nat} (hi : i < 24)
    (h : heapAllocatorIndex i = some k) : i ∈ heapAllocatorStockIndices := by
  rcases heapAllocatorIndex_mem_of_lt i k hi h with hmem | heq
  · exact List.mem_append_left _ (List.mem_map_of_mem hmem)
  · have hi20 : i = 20 := by simp only [Prod.mk.injEq] at heq; exact heq.1
    subst hi20
    exact List.mem_append_right _ (List.mem_singleton_self 20)

/-- At a defined index the sparse certificate bounds the stock code length by the extracted
partner's, which is all `blocks_disjoint` needs to compare the ranges. -/
theorem heapAllocator_stock_length_le {i k : Nat} (hi : i < 24)
    (h : heapAllocatorIndex i = some k) :
    (mallocngLib.blockLib i).text.code.length
      ≤ (alloyRlpHeapMultiLib.blockLib k).text.code.length := by
  have hc := List.all_eq_true.mp heapAllocator_sparse_index_certificates i
    (heapAllocator_mem_stockIndices hi h)
  simp only [Bool.and_eq_true, h, decide_eq_true_eq] at hc
  exact hc.1.2.2

/-- The extracted block table and `blockLib` agree on code length. -/
theorem heapAllocator_heap_blockLib_length {k : Nat}
    (hk : k < alloyRlpHeapMultiLib.blocks.length) :
    (alloyRlpHeapMultiLib.blocks[k]).code.length
      = (alloyRlpHeapMultiLib.blockLib k).text.code.length := by
  rw [MultiPlacedLib.blockLib_text hk]

/-! ### `blocks_ok`

At a paired index the carried block *is* the stock block
(`heapAllocatorCarried_blockLib_eq`), so it suffices to move the stock block's sparse witness to the
carried placement. Both placements share `base` and `relax` definitionally, and they agree on `ρ` at
every relocation symbol of the block because the carried and stock tables agree on
`lookupBlockSym` there. -/

theorem heapAllocatorCarried_blocks_ok_paired {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) {i k : Nat} (hi : i < 24)
    (hik : (i, k) ∈ heapAllocatorBlocks) (hidx : heapAllocatorIndex i = some k) :
    (heapAllocatorCarried.blockLib i).text.Placeable
      (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) i) := by
  rw [heapAllocatorCarried_blockLib_eq hi hidx]
  have hbase : (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) i).base
      = (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) i).base := rfl
  have hrelax : ∀ off,
      (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) i).relax off
        = (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) i).relax off :=
    fun _ => rfl
  have hsymNone := heapAllocatorText_lookup_src
    (List.all_eq_true.mp heapAllocator_code_certificates (i, k) hik)
  have hρ : ∀ r ∈ (mallocngLib.blockLib i).text.relocs,
      (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) i).ρ r.sym
        = (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) i).ρ r.sym := by
    intro r hr
    exact (heapAllocatorCarried_resolve_eq
      (heapAllocatorCarried_lookup_agree_at hik hr)).symm
  have hext : ∀ e ∈ (mallocngLib.blockLib i).text.externs,
      (mallocngLib.blockLib i).text.code.length
        ≤ ((heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) i).ρ e
            - (heapAllocatorCarried.blockPlacement
                (heapAllocatorSparsePlacement mpl) i).base).toNat := by
    intro e he
    have hExt := (heapAllocator_port_check_spec
      (List.all_eq_true.mp heapAllocator_port_certificates (i, k) hik)).2.1
    rw [hExt] at he
    exact absurd he (by simp)
  exact heapAllocator_placeable_congr hbase hrelax hsymNone hρ hext
    (heapAllocator_sparse_placeable mpl hp i k hik)

/-- Carried index `20` is the stock `memcpy` block. Its only symbol is `memcpy` at offset `0`, it has
no externs, and — the point that makes the `ρ` hypothesis free — it has *no relocations at all*. -/
theorem heapAllocatorCarried_blocks_ok_memcpy {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    (heapAllocatorCarried.blockLib 20).text.Placeable
      (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) 20) := by
  rw [heapAllocatorCarried_blockLib_eq (by decide) heapAllocatorIndex_twenty]
  have hbase : (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) 20).base
      = (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) 20).base := rfl
  have hrelax : ∀ off,
      (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) 20).relax off
        = (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) 20).relax off :=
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
    (heapAllocator_sparse_memcpy_placeable mpl hp)
  · intro r hr; exact (hnil r hr).elim
  · intro r hr; exact (hnil r hr).elim
  · intro e he; exact (hextnil e he).elim

/-- The blanked case, restated through `blockLib`: the empty placeholder is `Placeable` as soon as
the sparse fallback address is 4-aligned, which is its only geometric condition. -/
theorem heapAllocatorCarried_blocks_ok_blank' {mpl : MultiPlacement} {i : Nat} (hi : i < 24)
    (hidx : heapAllocatorIndex i = none) (hb0 : (mpl.base 0).toNat % 4 = 0) :
    (heapAllocatorCarried.blockLib i).text.Placeable
      (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) i) := by
  rw [heapAllocatorCarried_blockLib_blank hi hidx]
  have hbase : (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) i).base
      = mpl.base 0 := by
    simp [MultiPlacedLib.blockPlacement, heapAllocatorSparsePlacement, hidx]
  refine heapAllocatorBlankBlock_placeable _ ?_
  rw [hbase]
  exact hb0

/-- **`blocks_ok` for the carried sub-library.** The three cases are separated by the index map: a
defined index other than `41` is a paired block, `41` names index `20` only, and an undefined index
is one of the three blanked ones. -/
theorem heapAllocatorCarried_blocks_ok {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    ∀ (i : Nat) (hi : i < heapAllocatorCarried.blocks.length),
      heapAllocatorCarried.blocks[i].Placeable
        (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) i) := by
  intro i hi
  have hi24 : i < 24 := by simpa using hi
  rw [← MultiPlacedLib.blockLib_text (lib := heapAllocatorCarried) (i := i) hi]
  cases hidx : heapAllocatorIndex i with
  | none => exact heapAllocatorCarried_blocks_ok_blank' hi24 hidx (heapAllocator_base_zero_align hp)
  | some k =>
    by_cases hk41 : k = 41
    · subst hk41
      have hi20 : i = 20 := heapAllocatorCarried_eq_twenty hi24 hidx
      subst hi20
      exact heapAllocatorCarried_blocks_ok_memcpy hp
    · have hmem : (i, k) ∈ heapAllocatorBlocks := by
        rcases heapAllocatorIndex_mem_of_lt i k hi24 hidx with h | h
        · exact h
        · have hk : k = 41 := by simp only [Prod.mk.injEq] at h; exact h.2
          exact absurd hk hk41
      exact heapAllocatorCarried_blocks_ok_paired hp hi24 hmem hidx

/-! ### `blocks_disjoint`

A placeholder has zero length, so a mixed pair is disjoint as soon as *either* end of the paired
block's extracted range lies on the correct side of `mpl.base 0`. Extracted disjointness against
block `0` supplies exactly that disjunction, and the stock code is no longer than the extracted
partner's, so the stock range sits inside the extracted one.

The three cases are therefore all closed by rewriting the carried bases and lengths to the extracted
ones and finishing with `omega`. -/

/-- The carried code length at a defined index, stated as an equality to the stock length. -/
theorem heapAllocatorCarried_length_of_index {i k : Nat} (hi : i < 24)
    (hidx : heapAllocatorIndex i = some k) :
    (heapAllocatorCarried.blockLib i).text.code.length
      = (mallocngLib.blockLib i).text.code.length := by
  rw [heapAllocatorCarried_blockLib_eq hi hidx]

/-- The carried code length at a blanked index is zero. -/
theorem heapAllocatorCarried_length_of_absent {i : Nat} (hi : i < 24)
    (hidx : heapAllocatorIndex i = none) :
    (heapAllocatorCarried.blockLib i).text.code.length = 0 := by
  rw [heapAllocatorCarried_blockLib_blank hi hidx]
  exact heapAllocatorBlankBlock_length

/-- The sparse base at a defined carried index is the extracted partner's base. -/
theorem heapAllocatorCarried_base_of_index (mpl : MultiPlacement) {i k : Nat}
    (hidx : heapAllocatorIndex i = some k) :
    (heapAllocatorSparsePlacement mpl).base i = mpl.base k :=
  heapAllocator_sparse_base mpl i k hidx

/-- The sparse base at a blanked carried index is the fallback, extracted block `0`'s base. -/
theorem heapAllocatorCarried_base_of_absent (mpl : MultiPlacement) {i : Nat}
    (hidx : heapAllocatorIndex i = none) :
    (heapAllocatorSparsePlacement mpl).base i = mpl.base 0 := by
  simp [heapAllocatorSparsePlacement, hidx]

theorem heapAllocatorCarried_blocks_disjoint (mpl : MultiPlacement)
    (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    ∀ (i j : Nat) (hi : i < heapAllocatorCarried.blocks.length)
      (hj : j < heapAllocatorCarried.blocks.length), i < j →
      RangesDisjoint ((heapAllocatorSparsePlacement mpl).base i).toNat
        heapAllocatorCarried.blocks[i].code.length
        ((heapAllocatorSparsePlacement mpl).base j).toNat
        heapAllocatorCarried.blocks[j].code.length := by
  have hlen0 : 0 < alloyRlpHeapMultiLib.blocks.length := by decide
  intro i j hi hj hij
  have hi24 : i < 24 := by simpa using hi
  have hj24 : j < 24 := by simpa using hj
  rw [← MultiPlacedLib.blockLib_text (lib := heapAllocatorCarried) (i := i) hi,
    ← MultiPlacedLib.blockLib_text (lib := heapAllocatorCarried) (i := j) hj]
  cases hidx : heapAllocatorIndex i with
  | none =>
    rw [heapAllocatorCarried_length_of_absent hi24 hidx,
      heapAllocatorCarried_base_of_absent mpl hidx]
    cases hjdx : heapAllocatorIndex j with
    | none =>
      rw [heapAllocatorCarried_length_of_absent hj24 hjdx,
        heapAllocatorCarried_base_of_absent mpl hjdx]
      unfold RangesDisjoint
      omega
    | some l =>
      have hlenle := heapAllocator_stock_length_le hj24 hjdx
      have hdisj := hp.blocks_disjoint 0 l hlen0 (heapAllocator_index_heap_bound hj24 hjdx)
        (heapAllocator_index_pos hj24 hjdx)
      have hbr := heapAllocator_heap_blockLib_length
        (heapAllocator_index_heap_bound hj24 hjdx)
      rw [heapAllocatorCarried_length_of_index hj24 hjdx,
        heapAllocatorCarried_base_of_index mpl hjdx]
      unfold RangesDisjoint at hdisj ⊢
      omega
  | some k =>
    cases hjdx : heapAllocatorIndex j with
    | none =>
      have hlenle := heapAllocator_stock_length_le hi24 hidx
      have hdisj := hp.blocks_disjoint 0 k hlen0 (heapAllocator_index_heap_bound hi24 hidx)
        (heapAllocator_index_pos hi24 hidx)
      have hbr := heapAllocator_heap_blockLib_length
        (heapAllocator_index_heap_bound hi24 hidx)
      rw [heapAllocatorCarried_length_of_absent hj24 hjdx,
        heapAllocatorCarried_length_of_index hi24 hidx,
        heapAllocatorCarried_base_of_index mpl hidx,
        heapAllocatorCarried_base_of_absent mpl hjdx]
      unfold RangesDisjoint at hdisj ⊢
      omega
    | some l =>
      have hdisj := heapAllocator_sparse_blocks_disjoint mpl hp i j
        (heapAllocator_mem_stockIndices hi24 hidx) (heapAllocator_mem_stockIndices hj24 hjdx)
        (by omega)
      rw [heapAllocatorCarried_length_of_index hi24 hidx,
        heapAllocatorCarried_length_of_index hj24 hjdx]
      exact hdisj

/-! ### The data objects

The carried library keeps the stock library's nine data objects unchanged, so each carries a
renamed counterpart in the extraction: the rename sends the stock symbol to a symbol the extracted
image really defines (`heapAllocatorCarried_data_syms_renamed`), with the same byte length and the
same zero tail, at an alignment the stock one divides. That is exactly what is needed to move the
extracted `data_ok` field to the carried placement, where `ρ` is
`alloyRlpHeapMultiLib.resolve mpl` at the renamed symbol and the resolution therefore reduces to
`mpl.ρ` there. -/

/-- The per-object facts that let the extracted `data_ok` supply the carried one. All four are
properties of the static tables: the rename defines an extraction object of the same size at a
multiple of the stock alignment, and that object carries no relocation. -/
def heapAllocatorDataCheck : Bool :=
  mallocngLib.data.all fun d =>
    match alloyRlpHeapMultiLib.data.find? (fun e => e.sym == heapAllocatorSym d.sym) with
    | none => false
    | some e => decide (d.align ∣ e.align) && decide (e.bytes.length = d.bytes.length) &&
        decide (e.zeroTail = d.zeroTail) && decide (e.relocs = [])

set_option maxRecDepth 400000 in
theorem heapAllocator_data_certificates : heapAllocatorDataCheck = true := by
  decide

/-- The certificate projected at one stock data object: its renamed extraction counterpart, with the
size and alignment relations the transport needs. -/
theorem heapAllocator_data_check_spec {d : SymDataInfo} (hd : d ∈ mallocngLib.data) :
    ∃ e ∈ alloyRlpHeapMultiLib.data, e.sym = heapAllocatorSym d.sym ∧ d.align ∣ e.align ∧
      e.bytes.length = d.bytes.length ∧ e.zeroTail = d.zeroTail ∧ e.relocs = [] := by
  have h := List.all_eq_true.mp heapAllocator_data_certificates d hd
  cases hf : alloyRlpHeapMultiLib.data.find? (fun e => e.sym == heapAllocatorSym d.sym) with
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

/-- No stock data object carries a relocation. -/
theorem heapAllocator_stock_data_relocs_empty :
    ∀ d ∈ mallocngLib.data, d.relocs = [] := by
  have h : mallocngLib.data.all (fun d => d.relocs == []) = true := by decide
  intro d hd
  exact beq_iff_eq.mp (List.all_eq_true.mp h d hd)

/-- **`data_ok` for the carried sub-library.** The extracted field at the renamed symbol supplies the
alignment and the no-wrap bound, because the extraction's object has the same size and an alignment
the stock one divides. -/
theorem heapAllocatorCarried_data_ok {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    ∀ d ∈ heapAllocatorCarried.data,
      lookupBlockSym d.sym heapAllocatorCarried.blocks = none ∧ 0 < d.align ∧
        ((heapAllocatorSparsePlacement mpl).ρ d.sym).toNat % d.align = 0 ∧
        ((heapAllocatorSparsePlacement mpl).ρ d.sym).toNat + d.bytes.length + d.zeroTail
          ≤ 2 ^ 64 := by
  intro d hd
  have hd' : d ∈ mallocngLib.data := hd
  obtain ⟨e, he, hsym, hdvd, hlen, htail, -⟩ := heapAllocator_data_check_spec hd'
  obtain ⟨hnoneHeap, halign, hal, hnowrap⟩ := hp.data_ok e he
  have hρ : (heapAllocatorSparsePlacement mpl).ρ d.sym = mpl.ρ e.sym := by
    have hnone' : lookupBlockSym (heapAllocatorSym d.sym)
        alloyRlpHeapMultiLib.blocks = none := by rw [← hsym]; exact hnoneHeap
    simp only [heapAllocatorSparsePlacement, MultiPlacedLib.resolve, hnone']
    rw [hsym]
  have halpos : 0 < d.align := by
    have h : mallocngLib.data.all (fun d => decide (0 < d.align)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h d hd')
  have hnone : lookupBlockSym d.sym heapAllocatorCarried.blocks = none := by
    have h : mallocngLib.data.all (fun d =>
        decide (lookupBlockSym d.sym heapAllocatorCarried.blocks = none)) = true :=
      heapAllocatorCarried_data_not_carried_block
    exact of_decide_eq_true (List.all_eq_true.mp h d hd')
  refine ⟨hnone, halpos, ?_, ?_⟩
  · rw [hρ]
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hal))
  · rw [hρ, ← hlen, ← htail]
    exact hnowrap

/-- **`data_relocs_ok` for the carried sub-library** is vacuous: no stock data object carries a
relocation. -/
theorem heapAllocatorCarried_data_relocs_ok (mpl : MultiPlacement) :
    ∀ d ∈ heapAllocatorCarried.data, ∀ r ∈ d.relocs,
      0 < dataRelocWidth r.kind ∧ r.off + dataRelocWidth r.kind ≤ d.bytes.length ∧
      (r.kind = .abs32 → Abs32InRange
        (addSignedAddr (heapAllocatorCarried.resolve mpl r.sym) r.addend)) ∧
      (r.kind = .prel32 → Prel32InRange (mpl.ρ d.sym + BitVec.ofNat 64 r.off)
        (addSignedAddr (heapAllocatorCarried.resolve mpl r.sym) r.addend)) := by
  intro d hd r hr
  rw [heapAllocator_stock_data_relocs_empty d hd] at hr
  exact absurd hr (by simp)

/-! ### The whole-library witness

Assembling the nine fields gives a `MultiPlacedLib.Placeable` for the carried library at the sparse
placement. That is the shape the upstream body proofs consume from `MallocngMultiPlacement`, but
over the carried table instead of the stock one — which is exactly what the extraction can support,
since the three absent blocks no longer claim addresses or code. -/

/-- **The carried sub-library is `Placeable` at the sparse placement.** The only hypothesis is the
extracted library's own placement witness. -/
theorem heapAllocatorCarried_placeable {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    heapAllocatorCarried.Placeable (heapAllocatorSparsePlacement mpl) where
  blocks_ok := heapAllocatorCarried_blocks_ok hp
  blocks_disjoint := fun i j hi hj hij =>
    heapAllocatorCarried_blocks_disjoint mpl hp i j hi hj hij
  symbols_nodup := heapAllocatorCarried_symbols_nodup
  data_nodup := heapAllocatorCarried_data_nodup
  data_ok := heapAllocatorCarried_data_ok hp
  data_relocs_ok := heapAllocatorCarried_data_relocs_ok (heapAllocatorSparsePlacement mpl)

/-! ### The carried library's programs are the stock library's programs

At a paired index the carried block is the stock block whose sparse placement was already shown to
produce the extracted partner's code. The two *placements* differ only in `ρ`, and `patched` reads
`ρ` only at actual relocation symbols, which the two tables resolve identically
(`heapAllocatorCarried_lookup_agree_at`). So the placed programs agree on `base` and `code` — the two
things `CodeLoaded`, `subroutine_ok` and `Steps` observe. -/

theorem heapAllocatorCarried_patched_eq {mpl : MultiPlacement} {i k : Nat} (hi : i < 24)
    (hik : (i, k) ∈ heapAllocatorBlocks) (hidx : heapAllocatorIndex i = some k) :
    (heapAllocatorCarried.blockLib i).text.patched
        (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) i) =
      (mallocngLib.blockLib i).text.patched
        (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) i) := by
  have hc := List.all_eq_true.mp heapAllocator_code_certificates (i, k) hik
  rw [heapAllocatorCarried_blockLib_eq hi hidx]
  refine heapAllocator_patched_congr rfl rfl (heapAllocatorText_weakRefs_src hc)
    (heapAllocatorText_lookup_src hc) ?_
  intro r hr
  exact heapAllocatorCarried_resolve_eq (heapAllocatorCarried_lookup_agree_at hik hr)

/-- The carried program at a paired index and the stock sparse program there have the same code. -/
theorem heapAllocatorCarried_code_eq {mpl : MultiPlacement} {i k : Nat} (hi : i < 24)
    (hik : (i, k) ∈ heapAllocatorBlocks) (hidx : heapAllocatorIndex i = some k) :
    (heapAllocatorCarried.blockProgram (heapAllocatorSparsePlacement mpl) i).code =
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i).code :=
  heapAllocatorCarried_patched_eq hi hik hidx

/-- Same base: both programs read the sparse view's `base` at the same index. -/
theorem heapAllocatorCarried_base_eq (mpl : MultiPlacement) (i : Nat) :
    (heapAllocatorCarried.blockProgram (heapAllocatorSparsePlacement mpl) i).base =
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i).base :=
  rfl

/-- Stock `memcpy` carries no weak references either, which is what makes `patched`
placement-independent once its relocation list is empty. -/
theorem heapAllocator_memcpy_weakRefs :
    (mallocngLib.blockLib 20).text.weakRefs = [] := by
  rw [MultiPlacedLib.blockLib_text (by decide)]
  decide

/-- The carried program at the `memcpy` entry has the stock block's code: `memcpy` has no
relocations, so `patched` does not read `ρ` at all. -/
theorem heapAllocatorCarried_memcpy_code_eq (mpl : MultiPlacement) :
    (heapAllocatorCarried.blockProgram (heapAllocatorSparsePlacement mpl) 20).code =
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 20).code := by
  have hc : (mallocngLib.blockLib 20).text.relocs = [] := heapAllocator_memcpy_no_relocs
  have hcar : (heapAllocatorCarried.blockLib 20).text = (mallocngLib.blockLib 20).text :=
    heapAllocatorCarried_blockLib_eq (by decide) heapAllocatorIndex_twenty
  simp only [MultiPlacedLib.blockProgram, PlacedLib.program, hcar]
  refine heapAllocator_patched_congr rfl rfl heapAllocator_memcpy_weakRefs ?_ ?_
  · intro r hr; rw [hc] at hr; exact absurd hr (by simp)
  · intro r hr; rw [hc] at hr; exact absurd hr (by simp)

/-- The empty placeholder patches to no bytes under any placement. -/
theorem heapAllocatorBlankBlock_patched (pl : Placement) :
    heapAllocatorBlankBlock.patched pl = [] := by
  simp only [CodeBlock.patched, heapAllocatorBlankBlock_code, List.length_nil, Nat.zero_div,
    List.range_zero, List.flatMap_nil]

/-- At a blanked index the carried program has no code: the placeholder is empty, and the patched
bytes of an empty code block are empty. -/
theorem heapAllocatorCarried_code_blank {mpl : MultiPlacement} {i : Nat} (hi : i < 24)
    (hidx : heapAllocatorIndex i = none) :
    (heapAllocatorCarried.blockProgram (heapAllocatorSparsePlacement mpl) i).code = [] := by
  have hcar : (heapAllocatorCarried.blockLib i).text = heapAllocatorBlankBlock :=
    heapAllocatorCarried_blockLib_blank hi hidx
  simp only [MultiPlacedLib.blockProgram, PlacedLib.program, hcar,
    heapAllocatorBlankBlock_patched]

/-- At a blanked index the carried program sits at the sparse fallback. -/
theorem heapAllocatorCarried_base_blank {mpl : MultiPlacement} {i : Nat}
    (hidx : heapAllocatorIndex i = none) :
    (heapAllocatorCarried.blockProgram (heapAllocatorSparsePlacement mpl) i).base = mpl.base 0 := by
  have hb : (heapAllocatorSparsePlacement mpl).base i = mpl.base 0 := by
    simp only [heapAllocatorSparsePlacement, hidx, Option.getD_none]
  simp only [MultiPlacedLib.blockProgram, PlacedLib.program, MultiPlacedLib.blockPlacement, hb]

/-- **The carried library's placed programs are the stock library's placed programs** at every index
the extraction carries. This is the bridge a body port needs: it can prove its statements against
`heapAllocatorCarried` and read them back at the extracted blocks, or vice versa. -/
theorem heapAllocatorCarried_code_eq_of_mem {mpl : MultiPlacement} {i : Nat} (hi : i < 24)
    (hiS : i ∈ heapAllocatorStockIndices) :
    (heapAllocatorCarried.blockProgram (heapAllocatorSparsePlacement mpl) i).code =
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i).code := by
  rcases List.mem_append.mp hiS with hm | hm
  · obtain ⟨⟨j, k⟩, hjk, he⟩ := List.mem_map.mp hm
    change j = i at he
    subst j
    have hidx : heapAllocatorIndex i = some k := by
      have hs := List.all_eq_true.mp heapAllocator_sparse_certificates (i, k) hjk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.1
    exact heapAllocatorCarried_code_eq hi hjk hidx
  · have he : i = 20 := by simpa only [List.mem_singleton] using hm
    subst i
    exact heapAllocatorCarried_memcpy_code_eq mpl

/-- **The carried library is loaded wherever the extraction is.** The three blanked blocks have no
code, so their `CodeLoaded` is vacuous; every carried index is either paired (bridge to the stock
program, then the extracted image) or blank. -/
theorem heapAllocatorCarried_codeLoaded {mpl : MultiPlacement} {m : Memory}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) :
    heapAllocatorCarried.CodeLoaded (heapAllocatorSparsePlacement mpl) m := by
  intro i hi
  have hi24 : i < 24 := by simpa using hi
  cases hidx : heapAllocatorIndex i with
  | none =>
    refine heapAllocator_codeLoaded_of_code_nil _ _
      (heapAllocatorCarried_base_blank hidx ▸ heapAllocator_base_zero_align hp) ?_
    exact heapAllocatorCarried_code_blank hi24 hidx
  | some k =>
    have hiS := heapAllocator_mem_stockIndices hi24 hidx
    exact Program.CodeLoaded.of_base_code (heapAllocator_sparse_codeLoaded hh i hiS)
      (heapAllocatorCarried_base_eq mpl i) (heapAllocatorCarried_code_eq_of_mem hi24 hiS)

/-! ### Transport to the extracted blocks

Combining the carried/stock bridge with `HeapAllocatorSparse`'s stock/extracted bridge gives the
statement a body port ultimately needs: a contract proved over the carried library's program at a
paired index *is* a contract over the extracted block's program. So the six upstream bodies can be
discharged against the carried table — the only table that can be both `Placeable` and loaded at this
extraction — and then read at the extracted blocks the decoder actually calls. -/

/-- The carried program at a paired index has the extracted partner's code. -/
theorem heapAllocatorCarried_code_eq_extracted {mpl : MultiPlacement} {i k : Nat} (hi : i < 24)
    (hik : (i, k) ∈ heapAllocatorBlocks) (hidx : heapAllocatorIndex i = some k) :
    (heapAllocatorCarried.blockProgram (heapAllocatorSparsePlacement mpl) i).code =
      (alloyRlpHeapMultiLib.blockProgram mpl k).code :=
  (heapAllocatorCarried_code_eq hi hik hidx).trans
    (heapAllocator_sparse_patched mpl i k hik)

/-- The carried program at a paired index sits at the extracted partner's base. -/
theorem heapAllocatorCarried_base_eq_extracted {mpl : MultiPlacement} {i k : Nat}
    (hidx : heapAllocatorIndex i = some k) :
    (heapAllocatorCarried.blockProgram (heapAllocatorSparsePlacement mpl) i).base
      = (alloyRlpHeapMultiLib.blockProgram mpl k).base :=
  (heapAllocatorCarried_base_eq mpl i).trans (heapAllocator_sparse_base mpl i k hidx)

/-- **A contract proved over the carried library transfers to the extracted block.** Both programs
are hook-free and share the `svc` handler, so only `base` and `code` matter. -/
theorem heapAllocatorCarried_subroutine_ok_extracted {mpl : MultiPlacement} (i k : Nat)
    (hi : i < 24) (hik : (i, k) ∈ heapAllocatorBlocks) (hidx : heapAllocatorIndex i = some k)
    {entry : BitVec 64} {α : Type} {spec : Spec α}
    (h : subroutine_ok (heapAllocatorCarried.blockProgram (heapAllocatorSparsePlacement mpl) i)
      entry spec) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl k) entry spec :=
  subroutine_ok_of_same_base_code (heapAllocatorCarried_base_eq_extracted hidx)
    (heapAllocatorCarried_code_eq_extracted hi hik hidx)
    (fun pc => by simp only [MultiPlacedLib.externAt?_blockProgram_none]) rfl h

/-- The six upstream bodies the decoder's entry closure leaves open, as carried indices: stock
`nontrivial_free` (`5`), `__libc_free` (`6`), `__malloc_alloc_meta` (`7`), `alloc_slot` (`8`),
`__libc_malloc_impl` (`9`) and `__libc_realloc` (`14`), against extracted blocks `45`–`49` and `53`. -/
theorem heapAllocatorBody_pairing :
    (5, 45) ∈ heapAllocatorBlocks ∧ (6, 46) ∈ heapAllocatorBlocks ∧
      (7, 47) ∈ heapAllocatorBlocks ∧ (8, 48) ∈ heapAllocatorBlocks ∧
      (9, 49) ∈ heapAllocatorBlocks ∧ (14, 53) ∈ heapAllocatorBlocks := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end CaseStudies.AlloyRlp.Proofs
