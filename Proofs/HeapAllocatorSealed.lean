module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBaseTag
public import VerifiedLibraries.Mallocng.Proofs.Cells
public import ProofLib.SepLogic.HeapIntro

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- Diagnostic extra ghost mode. Its read-only marker agrees with the real
RLP block-zero byte and conflicts with the real stock block-zero byte. The
mode is never selected by initialization. It is not used by decoder proofs. -/
def sealedCore (A : MAddrs) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) : SepProp :=
  ⌜b = mallocngZeroBudget ∧ ivs = []⌝ ∗ (A.base ↦₈ᵣ 0x0b#8)

/-- Extend any interface with a ghost mode whose allocator entry preconditions
are unreachable in stock-loaded memory. Ordinary modes retain the original
interface exactly. This is a diagnostic construction, not an allocator premise. -/
def sealedIface (J : MallocngIface) : MallocngIface where
  MallocngHeap γ A tp brkStart brk b ivs := match γ with
    | 0 => sealedCore A b ivs ∗ MallocngRuntime A tp
    | n+1 => J.MallocngHeap n A tp brkStart brk b ivs
  MallocngCore γ A brkStart brk b ivs := match γ with
    | 0 => sealedCore A b ivs
    | n+1 => J.MallocngCore n A brkStart brk b ivs
  Block γ p n := match γ with
    | 0 => ⌜False⌝
    | k+1 => J.Block k p n
  block_noWrap γ p n := by
    cases γ with
    | zero => exact Entails.of_eq (by simp)
    | succ k => exact J.block_noWrap k p n

private theorem runtime_noRO (A : MAddrs) (tp : BitVec 64) :
    SepProp.NoRO (MallocngRuntime A tp) := by
  unfold MallocngRuntime
  exact SepProp.NoRO.sepConj
    (SepProp.NoRO.sepExists fun _ => SepProp.NoRO.pointsTo32 _ _)
    (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo8 _ _) (SepProp.NoRO.pointsTo64 _ _))

private theorem runtime_bounded (A : MAddrs) (tp : BitVec 64) :
    SepProp.BoundedFootprint (MallocngRuntime A tp) 13 := by
  unfold MallocngRuntime
  exact SepProp.BoundedFootprint.sepConj
    (SepProp.BoundedFootprint.sepExists fun _ => BoundedFootprint_pointsTo32 _ _)
    (SepProp.BoundedFootprint.sepConj (BoundedFootprint_pointsTo8 _ _)
      (BoundedFootprint_pointsTo64 _ _))

/-- The extra mode has only fourteen physical cells, so it satisfies every
reviewed footprint bound at the zero budget without hidden heap resources. -/
theorem sealed_footprint (A : MAddrs) (tp : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (heap : Heap)
    (hh : SepProp.Holds (sealedCore A b ivs ∗ MallocngRuntime A tp) heap) :
    (b.liveCost ≤ b.peakCost ∧ b.liveCount ≤ b.peakCount) ∧
      (ivs.length ≤ 48 + 2 * b.peakCount ∧
        (ivs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * b.peakCost ∧
        ∀ iv ∈ ivs, iv.1.toNat + iv.2 ≤ 2 ^ 48) ∧
      (∃ allIvs : List (BitVec 64 × Nat),
        allIvs.length ≤ 64 + 2 * b.peakCount ∧
        (allIvs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * b.peakCost ∧
        ∀ a : BitVec 64, (heap a ≠ none ∨ heap.mapped a = true) → MallocngInIntervals allIvs a) ∧
      ∃ dom : List (BitVec 64),
        dom.length ≤ MallocngBaseOverhead + MallocngLinearFactor * b.peakCost ∧
        ∀ a : BitVec 64, (heap a ≠ none ∨ heap.mapped a = true) → a ∈ dom := by
  have hbnd : SepProp.BoundedFootprint (sealedCore A b ivs ∗ MallocngRuntime A tp) 14 := by
    unfold sealedCore
    apply SepProp.BoundedFootprint.sepConj (B₁ := 1) (B₂ := 13)
    · apply SepProp.BoundedFootprint.pure_sepConj
      intro _
      simpa only [pointsToBytesRO_singleton, List.length_cons, List.length_nil] using
        BoundedFootprint_pointsToBytesRO A.base [0x0b#8] (by decide)
    · exact runtime_bounded A tp
  obtain ⟨dom, hlen, hdom⟩ := hbnd heap hh
  have hperm : sealedCore A b ivs ∗ MallocngRuntime A tp =
      ⌜b = mallocngZeroBudget ∧ ivs = []⌝ ∗ ((A.base ↦₈ᵣ 0x0b#8) ∗ MallocngRuntime A tp) := by
    unfold sealedCore
    ac_rfl
  rw [hperm] at hh
  obtain ⟨rfl, rfl⟩ := (SepProp.holds_pure_sepConj hh).1
  refine ⟨by decide, by simp [mallocngZeroBudget, MallocngBaseOverhead], ?_,
    dom, by simpa [mallocngZeroBudget, MallocngBaseOverhead] using Nat.le_trans hlen (by decide), hdom⟩
  refine ⟨dom.map (fun a => (a, 1)), ?_, ?_, ?_⟩
  · simp only [List.length_map, mallocngZeroBudget]
    omega
  · have hsum : ∀ ds : List (BitVec 64),
        ((ds.map (fun a => (a, 1))).map Prod.snd).sum = ds.length := by
      intro ds
      induction ds with
      | nil => rfl
      | cons a ds ih => simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_comm] using congrArg (1 + ·) ih
    rw [hsum]
    simpa [mallocngZeroBudget, MallocngBaseOverhead] using Nat.le_trans hlen (by decide)
  · intro a ha
    exact ⟨(a, 1), List.mem_map.mpr ⟨a, hdom a ha, rfl⟩, by simp⟩

/-- Every well-formedness and initialization law allows the extra mode. -/
theorem sealed_ifaceFacts (J : MallocngIface) (hf : MallocngIfaceFacts J) :
    MallocngIfaceFacts (sealedIface J) where
  init := by
    dsimp only [mallocngInitStmt]
    intro mpl tp brkStart auxvPtr R m htp htp' hbrk hm
    obtain ⟨γ, hγ⟩ := hf.init mpl tp brkStart auxvPtr R m htp htp' hbrk hm
    exact ⟨γ+1, hγ⟩
  init_resources := by
    intro A tp brkStart htp htp' hbrk
    apply Entails.trans (hf.init_resources A tp brkStart htp htp' hbrk)
    apply bupd_mono
    apply Entails.sepExists_elim
    intro γ
    exact Entails.sepExists_right (γ+1) (Entails.refl _)
  heap_split_runtime := by
    intro γ A tp brkStart brk b ivs
    cases γ with
    | zero => rfl
    | succ γ => exact hf.heap_split_runtime γ A tp brkStart brk b ivs
  heap_roSplit := by
    intro γ A tp brkStart brk b ivs
    cases γ with
    | zero =>
      refine ⟨A.base ↦₈ᵣ 0x0b#8, ⌜b = mallocngZeroBudget ∧ ivs = []⌝ ∗ MallocngRuntime A tp,
        ?_, pointsTo8RO_dup _ _, ?_⟩
      · dsimp only [sealedIface, sealedCore]
        ac_rfl
      · exact SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (runtime_noRO A tp)
    | succ γ => exact hf.heap_roSplit γ A tp brkStart brk b ivs
  block_noRO := by
    intro γ p n heap a v hh
    cases γ with
    | zero =>
      have hh' : SepProp.Holds (⌜False⌝ ∗ emp) heap := by simpa only [sealedIface, sepConj_emp] using hh
      exact False.elim (SepProp.holds_pure_sepConj hh').1
    | succ γ => exact hf.block_noRO γ p n heap a v hh
  block_nonnull := by
    intro γ p n
    cases γ with
    | zero => simp only [sealedIface, sepConj_pure_false]; exact Entails.refl _
    | succ γ => exact hf.block_nonnull γ p n
  block_exclusive := by
    intro γ p₁ n₁ p₂ n₂
    cases γ with
    | zero => simp only [sealedIface, sepConj_pure_false]; exact Entails.refl _
    | succ γ => exact hf.block_exclusive γ p₁ n₁ p₂ n₂
  heap_footprint_bound := by
    intro γ A tp brkStart brk b ivs heap hh
    cases γ with
    | zero => exact sealed_footprint A tp b ivs heap hh
    | succ γ => exact hf.heap_footprint_bound γ A tp brkStart brk b ivs heap hh

/-- Normal ghost modes preserve the whole malloc specification. -/
theorem sealed_mallocSpec_succ (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : MAddrs) :
    allocatorMallocSpec (sealedIface J) svc (γ+1) A = allocatorMallocSpec J svc γ A := rfl

/-- Normal ghost modes preserve the whole realloc specification. -/
theorem sealed_reallocSpec_succ (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : MAddrs) :
    allocatorReallocSpec (sealedIface J) svc (γ+1) A = allocatorReallocSpec J svc γ A := rfl

/-- Normal ghost modes preserve the whole free specification. -/
theorem sealed_freeSpec_succ (J : MallocngIface) (γ : GhostName) (A : MAddrs) :
    allocatorFreeSpec (sealedIface J) (γ+1) A = allocatorFreeSpec J γ A := rfl

/-- A block-zero loaded-code fact alone fixes the stock marker byte. -/
theorem sealed_stock_zero_byte {mpl : MultiPlacement} {m : Memory}
    (h0 : (VerifiedLibraries.mallocngLib.blockProgram mpl 0).CodeLoaded m) :
    m.read8 (mpl.base 0) = 0x40#8 := by
  have hpos : 0 < (VerifiedLibraries.mallocngLib.blockProgram mpl 0).code.length := by
    change 0 < ((VerifiedLibraries.mallocngLib.blockLib 0).text.patched
      (VerifiedLibraries.mallocngLib.blockPlacement mpl 0)).length
    rw [CodeBlock.length_patched]
    decide
  have hb := h0.byte_eq 0 hpos
  have hw : (VerifiedLibraries.mallocngLib.blockLib 0).text.patchedWord
      (VerifiedLibraries.mallocngLib.blockPlacement mpl 0) 0 = 0xd53bd040#32 :=
    (CodeBlock.patchedWord_of_relocAt_none (by decide)).trans (by decide)
  have ht := CodeBlock.take4_drop_patched
    (blk := (VerifiedLibraries.mallocngLib.blockLib 0).text)
    (pl := VerifiedLibraries.mallocngLib.blockPlacement mpl 0) (off := 0) (by decide) (by decide)
  rw [hw] at ht
  have hg := congrArg (fun xs => xs[0]?) ht
  have hc : (VerifiedLibraries.mallocngLib.blockProgram mpl 0).code[0]'hpos = 0x40#8 := by
    have hg' : (VerifiedLibraries.mallocngLib.blockProgram mpl 0).code[0]? =
        (bytesOfWordLE 0xd53bd040#32)[0]? := by
      simpa [MultiPlacedLib.blockProgram, PlacedLib.program] using hg
    rw [show (bytesOfWordLE 0xd53bd040#32)[0]? = some 0x40#8 by decide,
      List.getElem?_eq_getElem hpos] at hg'
    exact Option.some.inj hg'
  rw [hc] at hb
  simpa only [MultiPlacedLib.blockProgram, PlacedLib.program,
    MultiPlacedLib.blockPlacement, BitVec.add_zero] using hb

/-- An extra-mode environment is incompatible with stock code loading at its
nominal base. The incompatibility is with a real frozen instruction byte. -/
theorem sealed_env_stock_contra {J : MallocngIface} {mpl : MultiPlacement}
    {s : State} {R : SepProp} {tp brkStart : BitVec 64}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    (hc : (VerifiedLibraries.mallocngLib.blockProgram mpl 0).CodeLoaded s.mem)
    (hm : s.mem ⊨ MallocngEnv (sealedIface J) 0 (mallocngAddrsOfPlacement mpl)
      tp brkStart b ivs s ∗ R) : False := by
  have hb := sealed_stock_zero_byte hc
  have hmark : s.mem.read8 (mpl.base 0) = 0x0b#8 := by
    apply (IsBlockRO.pointsTo8RO (mpl.base 0) 0x0b#8).read
      (R := ⌜s.tpidrEl0 = tp ∧ s.brkStart = brkStart⌝ ∗
        ⌜b = mallocngZeroBudget ∧ ivs = []⌝ ∗
        MallocngRuntime (mallocngAddrsOfPlacement mpl) tp ∗ R)
    apply Satisfies.mono ?_ hm
    dsimp only [MallocngEnv, sealedIface, sealedCore, mallocngAddrsOfPlacement]
    sep_entail
  rw [hb] at hmark
  contradiction


theorem sealed_malloc_ok {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : AllocatorContract J mpl) (γ : GhostName) :
    subroutine_ok (VerifiedLibraries.mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 4)
      ((heapAllocatorSparsePlacement mpl).base 4)
      (withStockCL mpl heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorMallocSpec (sealedIface J) Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
          ((heapAllocatorSparsePlacement mpl).base 4))) := by
  cases γ with
  | succ γ => simpa only [sealed_mallocSpec_succ] using hAlloc.malloc_ok γ
  | zero =>
    apply subroutine_ok_iff.2
    intro x R s0 hpc hrun hpre hsp
    simp only [withStockCL, ToBaseSpec.toSpec, allocatorMallocSpec] at hpre
    have hcl : heapStockLoaded mpl heapAllocatorStockIndices s0.mem := by
      simpa only [satisfies_pure] using
        Satisfies.of_sep_right (Satisfies.of_sep_left hpre)
    have hp := Satisfies.of_sep_left (Satisfies.of_sep_left hpre)
    have he := Satisfies.of_sep_right hp
    exact False.elim (sealed_env_stock_contra (hcl 0 (by decide)) he)

theorem sealed_realloc_ok {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : AllocatorContract J mpl) (γ : GhostName) :
    subroutine_ok (VerifiedLibraries.mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 13)
      ((heapAllocatorSparsePlacement mpl).base 13)
      (withStockCL mpl heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorReallocSpec (sealedIface J) Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
          ((heapAllocatorSparsePlacement mpl).base 13))) := by
  cases γ with
  | succ γ => simpa only [sealed_reallocSpec_succ] using hAlloc.realloc_ok γ
  | zero =>
    apply subroutine_ok_iff.2
    intro x R s0 hpc hrun hpre hsp
    simp only [withStockCL, ToBaseSpec.toSpec, allocatorReallocSpec] at hpre
    have hcl : heapStockLoaded mpl heapAllocatorStockIndices s0.mem := by
      simpa only [satisfies_pure] using
        Satisfies.of_sep_right (Satisfies.of_sep_left hpre)
    have hp := Satisfies.of_sep_left (Satisfies.of_sep_left hpre)
    have he := Satisfies.of_sep_right hp
    exact False.elim (sealed_env_stock_contra (hcl 0 (by decide)) (Satisfies.of_sep_right he))

theorem sealed_free_ok {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : AllocatorContract J mpl) (γ : GhostName) :
    subroutine_ok (VerifiedLibraries.mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 3)
      ((heapAllocatorSparsePlacement mpl).base 3)
      (withStockCL mpl heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorFreeSpec (sealedIface J) γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
          ((heapAllocatorSparsePlacement mpl).base 3))) := by
  cases γ with
  | succ γ => simpa only [sealed_freeSpec_succ] using hAlloc.free_ok γ
  | zero =>
    apply subroutine_ok_iff.2
    intro x R s0 hpc hrun hpre hsp
    simp only [withStockCL, ToBaseSpec.toSpec, allocatorFreeSpec] at hpre
    have hcl : heapStockLoaded mpl heapAllocatorStockIndices s0.mem := by
      simpa only [satisfies_pure] using Satisfies.of_sep_right (Satisfies.of_sep_left hpre)
    have hp := Satisfies.of_sep_left (Satisfies.of_sep_left hpre)
    have he := Satisfies.of_sep_right hp
    exact False.elim (sealed_env_stock_contra (hcl 0 (by decide)) (Satisfies.of_sep_right he))

/-- The single reviewed allocator premise survives the extra mode. Its real
stock loading makes that mode unreachable at allocator entry. -/
theorem sealed_allocatorContract {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : AllocatorContract J mpl) : AllocatorContract (sealedIface J) mpl where
  malloc_ok := sealed_malloc_ok hAlloc
  realloc_ok := sealed_realloc_ok hAlloc
  free_ok := sealed_free_ok hAlloc

local macro "sealed_top_unreachable" : tactic => `(tactic| (
  apply subroutine_ok_iff.2
  intro x R s0 hpc hrun hpre hsp
  simp only [MultiPlacedLib.withCodeLoaded, ToBaseSpec.toSpec,
    mallocngMallocSpec, mallocngFreeSpec, mallocngReallocSpec,
    mallocngCallocSpec, mallocngAlignedAllocSpec, mallocngPosixMemalignSpec] at hpre
  have hcl := Satisfies.of_sep_right (Satisfies.of_sep_left hpre)
  simp only [satisfies_pure] at hcl
  have hp := Satisfies.of_sep_left (Satisfies.of_sep_left hpre)
  have he := Satisfies.of_sep_right hp
  first
  | exact False.elim (sealed_env_stock_contra (hcl 0 (by decide)) he)
  | exact False.elim (sealed_env_stock_contra (hcl 0 (by decide)) (Satisfies.of_sep_right he))))

/-- The complete upstream bundle also permits the extra mode. All six entry
contracts retain every outcome; the extra mode's stock-loaded precondition is
impossible rather than promising any allocator behavior in the extracted image. -/
theorem sealed_topFacts (J : MallocngIface) (hf : MallocngTopFacts J) :
    MallocngTopFacts (sealedIface J) where
  toMallocngIfaceFacts := sealed_ifaceFacts J hf.toMallocngIfaceFacts
  entries_ok := by
    intro mpl svc hp hs
    have he := hf.entries_ok mpl svc hp hs
    constructor
    · intro γ
      cases γ with
      | succ γ => exact he.malloc_ok γ
      | zero =>
        obtain ⟨hexp, i, off, hlk, _⟩ := he.malloc_ok 0
        refine ⟨hexp, i, off, hlk, ?_⟩
        sealed_top_unreachable
    · intro γ
      cases γ with
      | succ γ => exact he.free_ok γ
      | zero =>
        obtain ⟨hexp, i, off, hlk, _⟩ := he.free_ok 0
        refine ⟨hexp, i, off, hlk, ?_⟩
        sealed_top_unreachable
    · intro γ
      cases γ with
      | succ γ => exact he.calloc_ok γ
      | zero =>
        obtain ⟨hexp, i, off, hlk, _⟩ := he.calloc_ok 0
        refine ⟨hexp, i, off, hlk, ?_⟩
        sealed_top_unreachable
    · intro γ
      cases γ with
      | succ γ => exact he.realloc_ok γ
      | zero =>
        obtain ⟨hexp, i, off, hlk, _⟩ := he.realloc_ok 0
        refine ⟨hexp, i, off, hlk, ?_⟩
        sealed_top_unreachable
    · intro γ
      cases γ with
      | succ γ => exact he.alignedAlloc_ok γ
      | zero =>
        obtain ⟨hexp, i, off, hlk, _⟩ := he.alignedAlloc_ok 0
        refine ⟨hexp, i, off, hlk, ?_⟩
        sealed_top_unreachable
    · intro γ
      cases γ with
      | succ γ => exact he.posixMemalign_ok γ
      | zero =>
        obtain ⟨hexp, i, off, hlk, _⟩ := he.posixMemalign_ok 0
        refine ⟨hexp, i, off, hlk, ?_⟩
        sealed_top_unreachable

/-- Exact shape of the extra-mode environment in the reviewed address map.
It asks for runtime cells and a compatible frozen code byte, not allocator
private context. No satisfiability or execution is claimed by this equality. -/
theorem sealed_reviewed_env (J : MallocngIface) (mpl : MultiPlacement)
    (tp brkStart : BitVec 64) (s : State) :
    MallocngEnv (sealedIface J) 0 (heapMallocngAddrs mpl) tp brkStart
        mallocngZeroBudget [] s =
      ⌜s.tpidrEl0 = tp ∧ s.brkStart = brkStart⌝ ∗
        (mpl.base 0 ↦₈ᵣ 0x0b#8) ∗ MallocngRuntime (heapMallocngAddrs mpl) tp := by
  simp only [MallocngEnv, sealedIface, sealedCore, and_self, pure_true, emp_sepConj]
  rfl

/-- Even if another ghost name could be chosen for an allocator call, the
original extra mode cannot receive the reviewed nonempty successful output:
its own required allocation token is false. -/
theorem sealed_output_false (J : MallocngIface) (h : HeapContext)
    (out data : BitVec 64) (width capacity : Nat) (result : HeapResult)
    (he : result.error = 0) (hn : 0 < result.length) :
    heapOutput { h with iface := sealedIface J, γ := 0 } out data width capacity result =
      ⌜False⌝ := by
  by_cases hc : capacity = 0
  · subst capacity
    have hn0 : ¬ result.length ≤ 0 := by omega
    simp [heapOutput, he, hn0, sepConj_pure_false]
  · simp only [heapOutput, he, ne_eq, not_true_eq_false, hc, ↓reduceIte, sealedIface,
      pure_false_sepConj, sepConj_pure_false]

/-- Therefore every normal-return postcondition for a nonempty successful
result is impossible in the extra mode. Both reviewed bundles still hold
when they held for the original interface. This is a boundary diagnostic,
not an asserted counterexample execution or a disproof of the current concrete DecodeVecU8Correct target. -/
theorem sealed_post_false (J : MallocngIface) (mpl : MultiPlacement) (h : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) (m : CallMemory) (s0 sf : State)
    (he : result.error = 0) (hn : 0 < result.length) :
    (heapCallSpec mpl { h with iface := sealedIface J, γ := 0 }
      args bytes initial width result).post m s0 sf ⊢ ⌜False⌝ := by
  dsimp only [heapCallSpec]
  apply Entails.sepExists_elim
  intro data
  apply Entails.sepExists_elim
  intro capacity
  apply Entails.sepExists_elim
  intro budget
  rw [sealed_output_false J h m.output data width capacity result he hn]
  simp only [pure_false_sepConj, sepConj_pure_false]
  exact Entails.refl _

/-- Read-only ownership of an actual frozen executable byte can be adjoined
without consuming any existing resources. This is a memory-model lemma; it
does not establish any allocator or decoder behavior. -/
theorem sealed_marker_intro {m : Memory} {P : SepProp} {a : BitVec 64}
    (hp : m.perm a = some Perm.rx) (hl : m.isLazyFree a = false)
    (hv : m.read8 a = 0x0b#8) (hm : m ⊨ P) : m ⊨ (a ↦₈ᵣ 0x0b#8) ∗ P := by
  obtain ⟨heap, hh, hmatch⟩ := Satisfies.elim hm
  have hread : m.Readable a 1 := by
    intro x hx
    have heq : x = a := by
      simp only [InRegion] at hx
      bv_omega
    subst x
    exact ⟨by rw [hp]; rfl, hl⟩
  have hro := IsBlockRO.regionHeapRO_matches a 1 m hread
  have hmatch' := hmatch
  unfold Heap.Matches at hmatch'
  have hd : (regionHeapRO a 1 m).Disjoint heap := by
    refine Heap.Disjoint.of_phys_left (ha := by simp only [regionHeapRO])
      (hf := by simp only [regionHeapRO]) (hm := by simp only [regionHeapRO]) fun x => ?_
    by_cases hx : InRegion a 1 x
    · have heq : x = a := by
        simp only [InRegion] at hx
        bv_omega
      subst x
      cases hhx : heap.phys a with
      | none => exact Or.inr (Or.inl rfl)
      | some c =>
        cases c with
        | rw v => have hb := (hmatch'.1 a (.rw v) hhx).2.1; rw [hp] at hb; contradiction
        | ro v =>
          have hb := (hmatch'.1 a (.ro v) hhx).1
          exact Or.inr (Or.inr ⟨v, by simp only [regionHeapRO, hx, ↓reduceIte, hb], rfl⟩)
        | protNone v => have hb := (hmatch'.1 a (.protNone v) hhx).2.1; rw [hp] at hb; contradiction
        | lazy =>
          have hb : m.perm a = some Perm.rw := hmatch'.1 a .lazy hhx
          rw [hp] at hb
          contradiction
        | protNoneLazy =>
          have hb : m.perm a = some Perm.protNone := hmatch'.1 a .protNoneLazy hhx
          rw [hp] at hb
          contradiction
    · exact Or.inl (by simp only [regionHeapRO, hx, ↓reduceIte])
  exact Satisfies.sepConj_intro hd ((IsBlockRO.pointsTo8RO a 0x0b#8).iff _ |>.mpr ⟨m, hv, rfl⟩)
    hh (Heap.Matches.union hro hmatch)

/-- Any satisfiable ordinary reviewed precondition at zero budget also gives
an extra-mode reviewed precondition in the *same actual machine state*. The
ordinary private heap is retained in the separating frame, and the marker is
derived from loaded real code. This is conditional on an ordinary satisfiable
caller, not a claim of a global placement or memory satisfiability model. -/
theorem sealed_pre_of_reviewed (mpl : MultiPlacement) (h : HeapContext)
    (hf : MallocngIfaceFacts h.iface)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) (m : CallMemory) (s : State) (R : SepProp)
    (hb : h.budget = mallocngZeroBudget) (hi : h.dynamicIvs = [])
    (hc : alloyRlpHeapMultiLib.CodeLoaded mpl s.mem)
    (hm : s.mem ⊨ (heapCallSpec mpl h args bytes initial width result).pre m s ∗ R) :
    s.mem ⊨ (heapCallSpec mpl { h with iface := sealedIface h.iface, γ := 0 }
      args bytes initial width result).pre m s ∗
      (h.iface.MallocngCore h.γ (heapMallocngAddrs mpl) h.brkStart s.brk h.budget h.dynamicIvs ∗ R) := by
  have h0 := hc 0 (by decide)
  have hpos : 0 < (alloyRlpHeapMultiLib.blockProgram mpl 0).code.length := by
    change 0 < ((alloyRlpHeapMultiLib.blockLib 0).text.patched
      (alloyRlpHeapMultiLib.blockPlacement mpl 0)).length
    rw [CodeBlock.length_patched]
    decide
  have hperm : s.mem.perm (mpl.base 0) = some Perm.rx := by
    simpa only [MultiPlacedLib.blockProgram, PlacedLib.program,
      MultiPlacedLib.blockPlacement, BitVec.add_zero] using h0.perm_eq 0 hpos
  have hlazy : s.mem.isLazyFree (mpl.base 0) = false := by
    simpa only [MultiPlacedLib.blockProgram, PlacedLib.program,
      MultiPlacedLib.blockPlacement, BitVec.add_zero] using h0.isLazyFree_eq 0 hpos
  have hm' := sealed_marker_intro hperm hlazy (heap_codeLoaded_base_byte hc) hm
  apply Satisfies.mono ?_ hm'
  dsimp only [heapCallSpec, MallocngEnv, sealedIface, sealedCore]
  rw [hf.heap_split_runtime]
  simp only [hb, hi, and_self, pure_true, emp_sepConj]
  dsimp only [HeapResourcesFit, heapMappedReserve, heapStepReserve, heapPeakCost, heapPeakCount]
  sep_entail

/-- Stronger conditional boundary obstruction than a same-ghost base tag:
from any satisfiable zero-budget reviewed caller and both bundles, construct
another caller in the same actual state with both bundles and an impossible
nonempty-success normal postcondition. This does not supply a normal/faulting
execution or exclude terminal OOM, so it does not refute the unrestricted
machine theorem by itself. -/
theorem heapAllocator_sealed_context_obstruction (mpl : MultiPlacement) (h : HeapContext)
    (hf : MallocngTopFacts h.iface) (hAlloc : AllocatorContract h.iface mpl)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) (m : CallMemory) (s : State) (R : SepProp)
    (hb : h.budget = mallocngZeroBudget) (hi : h.dynamicIvs = [])
    (he : result.error = 0) (hn : 0 < result.length)
    (hc : alloyRlpHeapMultiLib.CodeLoaded mpl s.mem)
    (hm : s.mem ⊨ (heapCallSpec mpl h args bytes initial width result).pre m s ∗ R) :
    ∃ (h' : HeapContext) (R' : SepProp),
      MallocngTopFacts h'.iface ∧ AllocatorContract h'.iface mpl ∧
      (s.mem ⊨ (heapCallSpec mpl h' args bytes initial width result).pre m s ∗ R') ∧
      ∀ sf, (heapCallSpec mpl h' args bytes initial width result).post m s sf ⊢ ⌜False⌝ := by
  refine ⟨{ h with iface := sealedIface h.iface, γ := 0 },
    h.iface.MallocngCore h.γ (heapMallocngAddrs mpl) h.brkStart s.brk h.budget h.dynamicIvs ∗ R,
    sealed_topFacts h.iface hf, sealed_allocatorContract hAlloc,
    sealed_pre_of_reviewed mpl h hf.toMallocngIfaceFacts args bytes initial width result m s R hb hi hc hm,
    fun sf => sealed_post_false h.iface mpl h args bytes initial width result m s sf he hn⟩

end CaseStudies.AlloyRlp.Proofs
