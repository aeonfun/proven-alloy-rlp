module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorPortStatic

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! ## Block `Placeable` depends only on a placement's base, `relax` and `ρ` on relocations

`CodeBlock.Placeable` inspects a placement through exactly four things: `pl.base`, `pl.relax`,
`pl.b2b` (via `relocTarget`), and `pl.ρ` (via `CodeBlock.resolve`), plus the block's own code,
relocation and symbol tables.

For the extracted allocator blocks every relocation symbol misses the block's own symbol table
(`heapAllocatorText_lookup_src`), so `b2bNext?` is always `none` and `relocTarget` is the plain
`target`. That removes `b2b` from the picture, leaving `base`, `relax`, and `ρ` at the relocations.

The `externs_ok` field is the one part that reads `ρ` at a *symbol* rather than at a relocation, so
it is transported as its own hypothesis; it is vacuous for these blocks, which have no externs.

This is the lemma that lets the carried sub-library of `HeapAllocatorSparsePlaceable` reuse, block
by block, the witness `heapAllocator_pair_placeable` derives from the extracted neighbour. -/

/-- If every relocation symbol misses the block's own table, `b2bNext?` never fires. -/
theorem heapAllocator_b2bNext_none {blk : CodeBlock}
    (h : ∀ r ∈ blk.relocs, lookup r.sym blk.symbols = none) {r : RelocEntry}
    (hr : r ∈ blk.relocs) : blk.b2bNext? r = none := by
  simp [CodeBlock.b2bNext?, h r hr]

/-- Hence the relocated target is the plain target. -/
theorem heapAllocator_relocTarget_eq_target {blk : CodeBlock} {pl : Placement}
    (h : ∀ r ∈ blk.relocs, lookup r.sym blk.symbols = none) {r : RelocEntry}
    (hr : r ∈ blk.relocs) (off : Nat) :
    blk.relocTarget pl off r = blk.target pl r := by
  simp [CodeBlock.relocTarget, heapAllocator_b2bNext_none h hr]

/-- `CodeBlock.target` depends on the placement only through `ρ` at the relocation's own symbol,
because the symbol misses the block's table (so `resolve` never reads `base`). -/
theorem heapAllocator_target_congr {blk : CodeBlock} {pl ql : Placement}
    (hsymNone : ∀ r ∈ blk.relocs, lookup r.sym blk.symbols = none)
    (hρ : ∀ r ∈ blk.relocs, pl.ρ r.sym = ql.ρ r.sym) {r : RelocEntry} (hr : r ∈ blk.relocs) :
    blk.target pl r = blk.target ql r := by
  simp [CodeBlock.target, CodeBlock.resolve, hsymNone r hr, hρ r hr]

/-- The relocation range guard reads the placement only through `relax`; the two addresses are
arguments, and the pair predicates are properties of the block's own code. -/
theorem heapAllocator_relocInRange_congr {blk : CodeBlock} {pl ql : Placement}
    (hrx : ∀ off, pl.relax off = ql.relax off)
    {kind : RelocKind} {off : Nat} {place target : BitVec 64} :
    blk.relocInRange pl kind off place target = blk.relocInRange ql kind off place target := by
  cases kind <;> simp only [CodeBlock.relocInRange, hrx]

/-- **`CodeBlock.Placeable` is invariant under agreement of base, `relax` and `ρ` at the block's
relocations**, when the block's relocations all miss its own symbol table (so `b2b` is irrelevant)
and the extern fit clause is transported separately. -/
theorem heapAllocator_placeable_congr {blk : CodeBlock} {pl ql : Placement}
    (hb : pl.base = ql.base)
    (hrx : ∀ off, pl.relax off = ql.relax off)
    (hsymNone : ∀ r ∈ blk.relocs, lookup r.sym blk.symbols = none)
    (hρ : ∀ r ∈ blk.relocs, pl.ρ r.sym = ql.ρ r.sym)
    (hext : ∀ e ∈ blk.externs, blk.code.length ≤ (ql.ρ e - ql.base).toNat)
    (h : blk.Placeable pl) : blk.Placeable ql := by
  obtain ⟨ha, hba, hnw, hla, hnd, hok, hrel, hsym, hexts⟩ := h
  have htgt : ∀ r ∈ blk.relocs, blk.target pl r = blk.target ql r :=
    fun r hr => heapAllocator_target_congr hsymNone hρ hr
  refine ⟨ha, ?_, ?_, hla, hnd, ?_, ?_, hsym, ?_⟩
  · rw [← hb]; exact hba
  · rw [← hb]; exact hnw
  · intro r hr
    obtain ⟨ho4, hbnd, hg⟩ := hok r hr
    refine ⟨ho4, hbnd, ?_⟩
    -- `b2b` is irrelevant here, so both placements' `relocTarget` are the plain `target`.
    have hrt : blk.relocTarget ql r.off r = blk.relocTarget pl r.off r := by
      rw [heapAllocator_relocTarget_eq_target hsymNone hr r.off,
        heapAllocator_relocTarget_eq_target hsymNone hr r.off]
      exact (htgt r hr).symm
    rw [hrt, ← hb,
      ← heapAllocator_relocInRange_congr (blk := blk) (pl := pl) (ql := ql) hrx
        (kind := r.kind) (off := r.off) (place := pl.base + BitVec.ofNat 64 r.off)
        (target := blk.relocTarget pl r.off r)]
    exact hg
  · intro off r hra hrl
    have hrmem : r ∈ blk.relocs := CodeBlock.relocAt?_mem hrl
    have hra' : blk.relaxedAt pl off = true := by
      unfold CodeBlock.relaxedAt at hra ⊢
      rw [hrx off]; exact hra
    have hp := hrel off r hra' hrl
    rw [hb, htgt r hrmem] at hp
    exact hp
  · intro e he
    obtain ⟨hn, _⟩ := hexts e he
    exact ⟨hn, hext e he⟩

end CaseStudies.AlloyRlp.Proofs
