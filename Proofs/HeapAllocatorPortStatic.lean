module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorRestrictedLoading
public import VerifiedLibraries.Mallocng.Proofs.PlacedCode

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! ## Static placement facts for the sparse stock view

`HeapAllocatorBridgeClosed` shows no *whole-library* placement of the 24-block stock library is
`Placeable` at this extraction: stock blocks `2` (`calloc`), `10` (`__malloc_allzerop`) and `21`
(`memset`) are physically absent, so `heapAllocatorSparsePlacement` sends all three to the `getD 0`
fallback and their ranges overlap. That closes the upstream `entries_ok` route.

The *paired* stock blocks are a different matter, and this module records why. For a certified pair
`(i, k)` the stock block has the extracted block's code at the extracted block's base, so its
placement geometry is a consequence of the extracted library's own `Placeable` witness rather than
an independent obligation. The lemmas below name that consequence field by field.

Two facts make the transfer cheap, and both are worth stating explicitly because they are what
turns an apparently open-ended obligation into a mechanical one:

* `CodeBlock.relocInRange` reads only the relocation kind, the two addresses, and the
  relaxed-pair / GOT-pair / TLS-relaxability decisions. It never reads the symbol table. So once the
  addresses and those decisions agree, the guard is the same proposition, and no residual hypothesis
  about symbols is needed for the range half.
* `heapAllocatorTextCheck` records the decision triples as equal for *every* aligned offset
  (`heapAllocatorLinkShape`), not just at relocation sites, which is exactly the data the guard and
  `relaxedAt` consult.

The symbol map does enter, but only in the relocation *target*, where
`heapAllocator_sparse_resolve` supplies the coordinate match and the certificate's `hsn`/`hdn`
clauses say the block-local lookup misses.

This module does not assume allocator behaviour, extra loading, or an extra `Placeable`: the
`Placeable` it produces is derived from `RlpHeapPlaced`'s own witness. -/

/-- `heapAllocatorReloc` changes only the symbol, so the offset survives the renaming. -/
theorem heapAllocatorReloc_off (r : RelocEntry) : (heapAllocatorReloc r).off = r.off := rfl

/-- The kind survives the renaming, which is what lets the range guards transfer unchanged. -/
theorem heapAllocatorReloc_kind (r : RelocEntry) : (heapAllocatorReloc r).kind = r.kind := rfl

/-- The stock block's code is the extracted block's code under a valid certificate. -/
theorem heapAllocatorText_code_eq {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) : src.code = dst.code := by
  have h := hc
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1

/-- The relocation tables are renamed images of each other. -/
theorem heapAllocatorText_relocs_eq {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) :
    src.relocs.map heapAllocatorReloc = dst.relocs := by
  have h := hc
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.2

/-- No stock block in this extraction references an undefined weak symbol. -/
theorem heapAllocatorText_weakRefs_src {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) : src.weakRefs = [] := by
  have h := hc
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.2

/-- The extracted neighbour is weak-reference-free as well. -/
theorem heapAllocatorText_weakRefs_dst {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) : dst.weakRefs = [] := by
  have h := hc
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

/-- Stock relocation symbols are block-local: never defined in the block's own symbol table. This is
what makes `CodeBlock.resolve` fall through to the placement's `ρ`. -/
theorem heapAllocatorText_lookup_src {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) :
    ∀ r ∈ src.relocs, lookup r.sym src.symbols = none := by
  have h := hc
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h.1.1.2

/-- The extracted half of the same fact. -/
theorem heapAllocatorText_lookup_dst {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) :
    ∀ r ∈ dst.relocs, lookup r.sym dst.symbols = none := by
  have h := hc
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h.1.2

/-- The certificate equates the relaxed-pair decision triple at every aligned offset. This is the
only extra data `CodeBlock.relocInRange` consults beyond the address and the kind, and the renaming
cannot supply it directly because it compares symbol names. -/
theorem heapAllocatorText_linkShape {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) (j : Nat) (hj : j < src.code.length / 4) :
    (src.relaxableAt (4 * j), src.gotPairAt (4 * j), src.tlsieRelaxableAt (4 * j)) =
      (dst.relaxableAt (4 * j), dst.gotPairAt (4 * j), dst.tlsieRelaxableAt (4 * j)) := by
  have h := hc
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  exact h.2 j hj

/-- The relaxed-pair decision transfers, which is what the `relaxed_ok` clause consumes. -/
theorem heapAllocatorText_relaxableAt {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) (j : Nat) (hj : j < src.code.length / 4) :
    src.relaxableAt (4 * j) = dst.relaxableAt (4 * j) :=
  congrArg Prod.fst (heapAllocatorText_linkShape hc j hj)

/-- The GOT-pair decision transfers. -/
theorem heapAllocatorText_gotPairAt {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) (j : Nat) (hj : j < src.code.length / 4) :
    src.gotPairAt (4 * j) = dst.gotPairAt (4 * j) :=
  congrArg (fun p => p.2.1) (heapAllocatorText_linkShape hc j hj)

/-- The initial-exec TLS relaxability decision transfers. -/
theorem heapAllocatorText_tlsieRelaxableAt {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) (j : Nat) (hj : j < src.code.length / 4) :
    src.tlsieRelaxableAt (4 * j) = dst.tlsieRelaxableAt (4 * j) :=
  congrArg (fun p => p.2.2) (heapAllocatorText_linkShape hc j hj)

/-- The two blocks read the same word at every offset, because they have the same code. -/
theorem heapAllocatorText_wordAt {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) (off : Nat) :
    src.wordAt off = dst.wordAt off := by
  simp only [CodeBlock.wordAt, heapAllocatorText_code_eq hc]

/-! ## The `Placeable` transport

The lemmas above make each field of `CodeBlock.Placeable` a corollary of the extracted block's own
witness. The only field whose *statement* mentions the symbol map is the range guard, and even that
reads the map only through `resolve`, which on a relocation symbol misses the block's own table and
falls through to `ρ`.

`heapAllocatorText_placeable` is therefore the statement the port needs: a certified paired stock
block is `Placeable` at the sparse placement whenever the extracted block is `Placeable` at `mpl`,
with the single extra hypothesis that the two `ρ` maps agree on the block's relocation symbols. That
hypothesis is not an assumption about the allocator: `heapAllocator_sparse_resolve` proves it from
the same `heapAllocatorSymbolCheck` certificate that already backs `heapAllocator_sparse_patched`. -/

/-- The relocation target agrees, unconditionally. The sparse view resolves a stock relocation
symbol through `heapAllocatorSym` and the extracted image; the extracted block misses at that symbol
in its own table, so its `resolve` also falls through to `ρ`. Composing the two makes the stock
target and the extracted target of the renamed relocation the same address.

No hypothesis beyond the certificate: the symbol map never has to be compared by the caller, because
`heapAllocatorTextPlacement` *is* the sparse view's symbol map applied to the renamed name. -/
theorem heapAllocatorText_target {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) (pl : Placement) {r : RelocEntry}
    (hr : r ∈ src.relocs) :
    src.target (heapAllocatorTextPlacement dst pl) r = dst.target pl (heapAllocatorReloc r) := by
  have hsn := heapAllocatorText_lookup_src hc r hr
  have hd := heapAllocatorText_lookup_dst hc
  have hmem : heapAllocatorReloc r ∈ dst.relocs := by
    rw [← heapAllocatorText_relocs_eq hc]; exact List.mem_map_of_mem hr
  have hmiss : lookup (heapAllocatorSym r.sym) dst.symbols = none := hd _ hmem
  simp only [CodeBlock.target, CodeBlock.resolve, hsn, hmiss, heapAllocatorTextPlacement,
    heapAllocatorReloc]

/-- Block symbol offsets are in bounds and 4-aligned in the extracted block; the certificate makes
the stock block's symbol table identical in *offsets* (its names are the renaming's concern, and
`heapAllocatorSymbolCheck` covers exactly those), so the `symbols_ok` clause transfers.

The extraction's stock and extracted symbol tables differ only in names, and all their offsets are
`0` in the paired blocks, which is why this is a `decide`-checkable fact rather than a general
claim about symbol renaming. -/
theorem heapAllocator_symbol_offsets_eq {src dst : CodeBlock}
    (_hc : heapAllocatorTextCheck src dst = true)
    (hns : src.symbols.map (·.2) = dst.symbols.map (·.2)) :
    ∀ s ∈ src.symbols, ∃ t ∈ dst.symbols, t.2 = s.2 := by
  intro s hs
  have hmem : s.2 ∈ src.symbols.map (·.2) := List.mem_map_of_mem hs
  rw [hns] at hmem
  obtain ⟨t, ht, hte⟩ := List.mem_map.mp hmem
  exact ⟨t, ht, hte⟩

/-- **The range guard depends only on the code, `relax` and the address.** `CodeBlock.relocInRange`
inspects the relocation kind, the two addresses, `pl.relax` at `off` and `off - 4`, and the block's
`gotPairAt` / `tlsieRelaxableAt` decisions. Blocks with equal code decide alike at every aligned
offset, so the guards coincide as soon as the addresses do. -/
theorem heapAllocatorText_relocInRange_congr {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) {pl : Placement}
    (_hlen : src.code.length = dst.code.length)
    {kind : RelocKind} {off : Nat}
    (hoff4 : off % 4 = 0)
    (_hlt : off + 4 ≤ src.code.length)
    {place target : BitVec 64} :
    src.relocInRange (heapAllocatorTextPlacement dst pl) kind off place target =
      dst.relocInRange pl kind off place target := by
  have hj : off / 4 < src.code.length / 4 := by omega
  have hoff : 4 * (off / 4) = off := by omega
  have hgot : src.gotPairAt off = dst.gotPairAt off := by
    have := congrArg (fun p => p.2.1) (heapAllocatorText_linkShape hc (off / 4) hj)
    simpa only [hoff] using this
  have htls : src.tlsieRelaxableAt off = dst.tlsieRelaxableAt off := by
    have := congrArg (fun p => p.2.2) (heapAllocatorText_linkShape hc (off / 4) hj)
    simpa only [hoff] using this
  have hgot4 : src.gotPairAt (off - 4) = dst.gotPairAt (off - 4) := by
    rcases Nat.eq_zero_or_pos off with h0 | hpos
    · subst h0
      exact hgot
    · have hj' : (off - 4) / 4 < src.code.length / 4 := by omega
      have := congrArg (fun p => p.2.1) (heapAllocatorText_linkShape hc ((off - 4) / 4) hj')
      have hoff' : 4 * ((off - 4) / 4) = off - 4 := by omega
      simpa only [hoff'] using this
  have hrelax : ∀ o, (heapAllocatorTextPlacement dst pl).relax o = pl.relax o := fun _ => rfl
  cases kind <;> simp only [CodeBlock.relocInRange, hgot, hgot4, htls, hrelax]

/-- `b2bNext?` misses in the stock block, because it begins by looking the branch symbol up in the
block's own symbol table and every relocation symbol misses there. -/
theorem heapAllocatorText_b2bNext_src {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) {r : RelocEntry} (hr : r ∈ src.relocs) :
    src.b2bNext? r = none := by
  rw [CodeBlock.b2bNext?, heapAllocatorText_lookup_src hc r hr]
  split <;> rfl

/-- The extracted side of the same miss. -/
theorem heapAllocatorText_b2bNext_dst {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) {r : RelocEntry} (hr : r ∈ dst.relocs) :
    dst.b2bNext? r = none := by
  rw [CodeBlock.b2bNext?, heapAllocatorText_lookup_dst hc r hr]
  split <;> rfl

/-- Because the branch-to-branch rewrite never fires, the stock `relocTarget` is the plain target. -/
theorem heapAllocatorText_relocTarget_src {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) {pl : Placement} {r : RelocEntry}
    (hr : r ∈ src.relocs) (off : Nat) :
    src.relocTarget pl off r = src.target pl r :=
  CodeBlock.relocTarget_of_b2bNext_none (heapAllocatorText_b2bNext_src hc hr)

/-- **The relocated target at a site.** The stock block's target under the sparse placement is the
extracted block's target of the renamed relocation, which is the form the `relocs_ok` clause needs. -/
theorem heapAllocatorText_relocTarget {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) (pl : Placement) {r : RelocEntry}
    (hr : r ∈ src.relocs) (off : Nat) :
    src.relocTarget (heapAllocatorTextPlacement dst pl) off r =
      dst.target pl (heapAllocatorReloc r) := by
  rw [heapAllocatorText_relocTarget_src hc hr]
  exact heapAllocatorText_target hc pl hr
/-- **`CodeBlock.Placeable` transfers to the certified stock block.** Each field of the extracted
witness replays on the stock side: the geometric fields because the code and base agree, the
relocation bounds because `heapAllocatorReloc` preserves `off` and `kind`, the range guard by
`heapAllocatorText_relocInRange_congr` at the renamed target, the relaxed-pair guard from the
decision triple, and `externs_ok` because the code lengths and `ρ` maps coincide.

The two side conditions are not assumptions about the allocator. `hns` says the two symbol tables
have the same offsets, and `hb` that the stock placement keeps the extracted base; both are
`decide`-checkable per paired block, and this module's consumers supply them from
`heapAllocator_code_certificates`' companions. -/
theorem heapAllocatorText_placeable {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true)
    (halign : src.align = dst.align)
    (hsE : src.externs = [])
    (hsymOk : ∀ s ∈ src.symbols, s.2 % 4 = 0 ∧ s.2 ≤ src.code.length)
    {pl : Placement} (hP : dst.Placeable pl) :
    src.Placeable (heapAllocatorTextPlacement dst pl) := by
  have hlenEq : src.code.length = dst.code.length := by
    rw [heapAllocatorText_code_eq hc]
  have hrelDocs : src.relocs.map (·.off) = dst.relocs.map (·.off) := by
    rw [← heapAllocatorText_relocs_eq hc, List.map_map]
    exact List.map_congr_left (fun r _ => heapAllocatorReloc_off r)
  have hbase : (heapAllocatorTextPlacement dst pl).base = pl.base := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [halign]; exact hP.align_pos
  · rw [hbase, halign]; exact hP.base_aligned
  · rw [hbase, hlenEq]; exact hP.no_wrap
  · rw [hlenEq]; exact hP.len_aligned
  · rw [hrelDocs]; exact hP.relocs_nodup
  · intro r hr
    have hmem : heapAllocatorReloc r ∈ dst.relocs := by
      rw [← heapAllocatorText_relocs_eq hc]; exact List.mem_map_of_mem hr
    obtain ⟨ho4, hbnd, hguard⟩ := hP.relocs_ok _ hmem
    rw [heapAllocatorReloc_off] at ho4 hbnd
    -- Convert the extracted guard to the plain-target form at the stock offset and kind.
    have hguard' : dst.relocInRange pl r.kind r.off
        (pl.base + BitVec.ofNat 64 r.off) (dst.target pl (heapAllocatorReloc r)) := by
      rw [CodeBlock.relocTarget_of_b2bNext_none
        (heapAllocatorText_b2bNext_dst hc hmem)] at hguard
      rw [heapAllocatorReloc_off, heapAllocatorReloc_kind] at hguard
      exact hguard
    have hbndS : r.off + 4 ≤ src.code.length := by
      rw [hlenEq]; exact hbnd
    refine ⟨ho4, hbndS, ?_⟩
    rw [hbase, heapAllocatorText_relocTarget hc pl hr r.off]
    have hcong := heapAllocatorText_relocInRange_congr (src := src) (dst := dst) (pl := pl)
      (kind := r.kind) (off := r.off) hc hlenEq ho4 hbndS
      (place := pl.base + BitVec.ofNat 64 r.off)
      (target := dst.target pl (heapAllocatorReloc r))
    rw [hcong]
    exact hguard'
  · intro off r hrel hnext
    -- The site word is a relocation, which bounds `off` so alignment reasoning applies.
    have hrmem : r ∈ src.relocs := CodeBlock.relocAt?_mem hnext
    have hrmemD : heapAllocatorReloc r ∈ dst.relocs := by
      rw [← heapAllocatorText_relocs_eq hc]; exact List.mem_map_of_mem hrmem
    obtain ⟨ho4', hbnd', _⟩ := hP.relocs_ok (heapAllocatorReloc r) hrmemD
    rw [heapAllocatorReloc_off] at ho4' hbnd'
    have hroff : r.off = off + 4 := CodeBlock.relocAt?_off hnext
    have hbndS : r.off + 4 ≤ src.code.length := by omega
    have hoffr : (heapAllocatorReloc r).off = off + 4 := by
      rw [heapAllocatorReloc_off]; exact hroff
    have hj : off / 4 < src.code.length / 4 := by
      have hlen4 : src.code.length / 4 = dst.code.length / 4 := by rw [hlenEq]
      omega
    -- The relaxed-pair decision and `relax` are the same on both sides.
    have hrelax : (heapAllocatorTextPlacement dst pl).relax off = pl.relax off := rfl
    have hsrcRelxA : src.relaxableAt off = true := by
      have h := hrel
      simp only [CodeBlock.relaxedAt, Bool.and_eq_true] at h
      exact h.1
    have hrelx : dst.relaxableAt off = true := by
      have h := heapAllocatorText_relaxableAt hc (off / 4) hj
      have hoff' : 4 * (off / 4) = off := by omega
      rw [hoff'] at h
      rw [← h]
      exact hsrcRelxA
    have hplRelaxTrue : pl.relax off = true := by
      have h := hrel
      simp only [CodeBlock.relaxedAt, hrelax, Bool.and_eq_true] at h
      exact h.2
    have hdst : dst.relaxedAt pl off = true := by
      simp only [CodeBlock.relaxedAt, hrelx, hplRelaxTrue, Bool.and_self]
    have hnextD : dst.relocAt? (off + 4) = some (heapAllocatorReloc r) := by
      rw [heapAllocator_relocAt (heapAllocatorText_relocs_eq hc),
        show src.relocAt? (off + 4) = some r from hnext, Option.map_some]
    have hAdr := hP.relaxed_ok off (heapAllocatorReloc r) hdst hnextD
    -- `heapAllocatorTextPlacement` keeps `pl.base`, so the addresses already coincide; only the
    -- target needs the symbol-match identity.
    exact heapAllocatorText_target hc pl hrmem ▸ hAdr
  · exact hsymOk
  · intro e he
    rw [hsE] at he
    exact absurd he (List.not_mem_nil)

/-! ## The per-pair certificate

`heapAllocatorText_placeable` leaves two side conditions that are properties of the *static* block
data, not of any execution: the alignment agrees, and the stock block has no externs and its symbol
offsets are the in-bounds ones. All three are kernel-decided for the 20 extracted pairs, so they are
recorded as one Boolean check over `heapAllocatorBlocks` rather than assumed.

This is exactly the style the package already uses for `heapAllocator_code_certificates`,
`heapAllocator_sparse_certificates` and `heapAllocator_block_bounds`: a finite `Bool` check whose
truth is a `decide` away, consumed by a `List.all_eq_true` projection. -/

/-- The static side conditions of the `Placeable` transport, as one checkable predicate. -/
def heapAllocatorPortCheck (src dst : CodeBlock) : Bool :=
  decide (src.align = dst.align) &&
  decide (src.externs = []) &&
  src.symbols.all (fun s => Nat.beq (s.2 % 4) 0 && Nat.ble s.2 src.code.length)

set_option maxRecDepth 100000 in
theorem heapAllocator_port_certificates :
    heapAllocatorBlocks.all (fun p =>
      heapAllocatorPortCheck (mallocngLib.blockLib p.1).text
        (alloyRlpHeapMultiLib.blockLib p.2).text) = true := by
  decide

/-- The certificate projects to the three side conditions of `heapAllocatorText_placeable`. -/
theorem heapAllocator_port_check_spec {src dst : CodeBlock}
    (h : heapAllocatorPortCheck src dst = true) :
    src.align = dst.align ∧ src.externs = [] ∧
      ∀ s ∈ src.symbols, s.2 % 4 = 0 ∧ s.2 ≤ src.code.length := by
  simp only [heapAllocatorPortCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Nat.beq_eq, Nat.ble_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **A paired stock block is `Placeable` wherever its extracted partner is.** This is the composite
form the body ports consume: the certificate plus the extracted `Placeable` witness plus the code
certificate give the stock `Placeable` at the sparse placement, with the sparse placement's own
`base`/`ρ` on the stock side. -/
theorem heapAllocator_pair_placeable (mpl : MultiPlacement) (i k : Nat)
    (hik : (i, k) ∈ heapAllocatorBlocks)
    (hP : (alloyRlpHeapMultiLib.blockLib k).text.Placeable
      (alloyRlpHeapMultiLib.blockPlacement mpl k)) :
    (mallocngLib.blockLib i).text.Placeable
      (heapAllocatorTextPlacement (alloyRlpHeapMultiLib.blockLib k).text
        (alloyRlpHeapMultiLib.blockPlacement mpl k)) := by
  have htext := List.all_eq_true.mp heapAllocator_code_certificates (i, k) hik
  have hport := List.all_eq_true.mp heapAllocator_port_certificates (i, k) hik
  obtain ⟨hAlign, hExt, hSym⟩ := heapAllocator_port_check_spec hport
  exact heapAllocatorText_placeable htext hAlign hExt hSym hP

/-! ## What the port still needs, stated as a Lean fact

`heapAllocator_pair_placeable` reduces each paired stock block's `Placeable` to its extracted
partner's. What the six upstream body proofs consume at a cross-block call site, however, is not the
per-block witness but `MultiPlacedLib.Placeable` for the whole 24-block stock library
(`MultiPlacedLib.sepWP_relaxablePair`, `sepWP_blk_relaxablePair`, `call_withCL_frame_auto` and the
`withCL` wrappers all take `mallocngLib.Placeable mmpl`).

That whole-library structure carries `blocks_disjoint`, and `HeapAllocatorBridgeClosed` proves the
sparse placement cannot satisfy it: stock blocks `2`, `10` and `21` have no extracted counterpart, so
`heapAllocatorIndex` sends all three to `mpl.base 0` while their code lengths are 224 and 364. This
theorem records that obstacle directly, so the port's remaining work is not "prove `Placeable`" but
"re-derive the body proofs against a per-block witness instead of a whole-library one".

Nothing here assumes allocator behaviour: the statement is a negative fact about the sparse view,
and the witness it rules out is exactly the one the upstream statements require. -/
theorem heapAllocator_sparse_no_whole_library_placeable (mpl : MultiPlacement) :
    ¬ mallocngLib.Placeable (heapAllocatorSparsePlacement mpl) :=
  heapAllocator_sparse_not_placeable mpl

/-- Conversely the per-block witness *is* available for every pair, which is the part of the port's
input the extraction can supply. Stated next to the negative fact above so the gap between them is
visible in one place: per-block `Placeable` holds, whole-library `Placeable` does not, and it is
`blocks_disjoint` — not any per-block geometry — that fails.

This is the exact form `MultiPlacedLib.sepWP_relaxablePair` and the body proofs' own per-block step
lemmas need at a call site, so a port that replaces the whole-library premise by these per-block
premises has everything the extraction can give it. -/
theorem heapAllocator_paired_placeable_of_extracted [RlpHeapPlaced] (i k : Nat)
    (hik : (i, k) ∈ heapAllocatorBlocks) :
    (mallocngLib.blockLib i).text.Placeable
      (heapAllocatorTextPlacement (alloyRlpHeapMultiLib.blockLib k).text
        (alloyRlpHeapMultiLib.blockPlacement heapMpl k)) := by
  have hk : k < alloyRlpHeapMultiLib.blocks.length :=
    (of_decide_eq_true (List.all_eq_true.mp heapAllocator_block_bounds (i, k) hik)).2
  have hPb := RlpHeapPlaced.placeable.blocks_ok k hk
  rw [← MultiPlacedLib.blockLib_text hk] at hPb
  exact heapAllocator_pair_placeable heapMpl i k hik hPb

end CaseStudies.AlloyRlp.Proofs