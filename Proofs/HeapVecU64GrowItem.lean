module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorPush
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64FullPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def heapU64GrowBudget (capacity : Nat) (bs : List (BitVec 8))
    (b : MallocngBudget) : MallocngBudget :=
  if capacity = 0 then mallocngAllocBudget true 32 b
  else mallocngReallocBudget true (some (8 * capacity, bs))
    (8 * max (2 * capacity) 4) b

def heapU64GrowOomRequest (capacity : Nat) : Nat :=
  if capacity = 0 then 32 else 8 * max (2 * capacity) 4 + MaxAlignedAllocAlign

/-- Keep the choice of allocation entry separate from normal mapping
accounting. The generic contract is exactly the previous effective-request
predicate; concrete rechecks can retain a tight OOM request in each branch. -/
def HeapU64GrowthOom (mpl : MultiPlacement) (J : MallocngIface)
    (γ : GhostName) (tp brkStart : BitVec 64) (capacity : Nat) (budget : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 sf : State) : Prop :=
  if capacity = 0 then HeapU8GrowthOom mpl J γ tp brkStart 32 budget ivs s0 sf
  else HeapU8GrowthOom mpl J γ tp brkStart
    (8 * max (2 * capacity) 4 + MaxAlignedAllocAlign) budget ivs s0 sf

/-- The proof-side branch split preserves the entire old generic outcome. -/
theorem heapU64GrowthOom_eq (mpl : MultiPlacement) (J : MallocngIface)
    (γ : GhostName) (tp brkStart : BitVec 64) (capacity : Nat) (budget : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 sf : State) :
    HeapU64GrowthOom mpl J γ tp brkStart capacity budget ivs s0 sf =
      HeapU8GrowthOom mpl J γ tp brkStart (heapU64GrowOomRequest capacity) budget ivs s0 sf := by
  by_cases hz : capacity = 0 <;>
    simp only [HeapU64GrowthOom, heapU64GrowOomRequest, hz, ↓reduceIte]

/-- Pure prefixes preserve either branch's reachable allocator entry. -/
theorem heapU64GrowthOom_prefix {mpl : MultiPlacement} {J : MallocngIface}
    {γ : GhostName} {tp brkStart : BitVec 64} {capacity : Nat} {budget : MallocngBudget}
    {P : Program} {s0 sm sf : State} {ivs0 ivsm : List (BitVec 64 × Nat)}
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (he : Steps P s0 sm)
    (hp : MallocngNoOrphanMappings ivs0 ivsm s0.mem sm.mem)
    (ho : HeapU64GrowthOom mpl J γ tp brkStart capacity budget ivsm sm sf) :
    HeapU64GrowthOom mpl J γ tp brkStart capacity budget ivs0 s0 sf := by
  by_cases hz : capacity = 0
  · simp only [HeapU64GrowthOom, hz, ↓reduceIte] at ho ⊢
    exact heapU8GrowthOom_prefix hn hsvc he hp ho
  · simp only [HeapU64GrowthOom, hz, ↓reduceIte] at ho ⊢
    exact heapU8GrowthOom_prefix hn hsvc he hp ho

def heapU64GrowOld (J : MallocngIface) (γ : GhostName) (data : BitVec 64)
    (capacity : Nat) (bs : List (BitVec 8)) : SepProp :=
  if capacity = 0 then emp else
    ⌜(MallocngInitBlock J γ).pureWf data (8 * capacity, bs)⌝ ∗
      (MallocngInitBlock J γ).interp data (8 * capacity, bs)

/-- Both capacity cases of the real growth call, with the full old vector
consumed exactly once and the pending u64 appended exactly once. -/
theorem heapVecU64_growCall_push [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (s0 : State) (value cursor oldData p tp brkStart : BitVec 64)
    (capacity remaining : Nat) (oldBs : List (BitVec 8))
    (rest : List UInt8) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcap : capacity < 2^62) (hreq : 8 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize)
    (hlen : oldBs.length = 8 * capacity) (hb : remaining < 2^64)
    (hpc : s0.pc = heapPl11.base + 656#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hx25 : s0.readReg64 .x25 = value)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none))
      (heapPl11.base + (if remaining = 0 then 692#64 else 420#64)) s0
      (heapU64LoopLocals s0.sp cursor oldData capacity capacity remaining ∗
        inputBytes p rest ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        heapU64GrowOld J γ oldData capacity oldBs ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (capacity + 1) ∧
        sf.readReg64 .x1 = s0.readReg64 .x23 ∧ heapU64LoopStable s0 sf ∧
        ∃ data : BitVec 64, sf.readReg64 .x24 = data ∧ data ≠ 0#64 ∧
          16 ∣ data.toNat ∧ data.toNat + 8 * max (2 * capacity) 4 < 2^64 ∧
          MallocngCallAccounting 16
            (MallocngStepBound (heapU64GrowOomRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ heapU64LoopLocals s0.sp cursor data (max (2 * capacity) 4) (capacity + 1) remaining ∗
            inputBytes p rest ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data
              (8 * max (2 * capacity) 4, oldBs ++ unpack64 value) ∗
            MallocngPostEnv J γ A tp brkStart (heapU64GrowBudget capacity oldBs b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜HeapU64GrowthOom heapMpl J γ tp brkStart capacity b ivs s0 sf⌝) := by
  by_cases hz : capacity = 0
  · subst capacity
    have hbs : oldBs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst oldBs
    simpa [heapU64GrowOld, heapU64GrowOomRequest, heapU64GrowBudget, HeapU64GrowthOom] using
      heapVecU64_growCall_malloc_push hAlloc γ s0 value cursor oldData p tp brkStart
        remaining rest b ivs hb hpc hrun hsp hx22 hx25 hcl
  · simpa only [heapU64GrowOld, heapU64GrowOomRequest, heapU64GrowBudget, HeapU64GrowthOom,
      ite_eq_right hz, sepConj_assoc] using
      heapVecU64_growCall_realloc_push hAlloc γ s0 value cursor oldData p tp brkStart
        capacity remaining oldBs rest b ivs (by omega) hcap hreq hlen hb hpc hrun hsp hx22 hx25 hcl

/-- A full-capacity successful item executes every real parsing instruction,
the actual malloc/realloc, both growth-frame returns, its pending word store
and the next branch. This covers every u64 value and every canonical width. -/
theorem heapVecU64_full_item [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (s0 : State) (first : UInt8) (tail : List UInt8) (value consumed : Nat)
    (p oldData tp brkStart : BitVec 64) (capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (ho : decodeUInt 8 (first :: tail) = .ok (value, consumed))
    (hcap : capacity < 2^62) (hreq : 8 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize)
    (hlen : oldBs.length = 8 * capacity) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let remaining := ((first :: tail).drop consumed).length
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none))
      (heapPl11.base + (if remaining = 0 then 692#64 else 420#64)) s0
      (heapU64LoopLocals s0.sp p oldData capacity capacity (first :: tail).length ∗
        inputBytes p (first :: tail) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        heapU64GrowOld J γ oldData capacity oldBs ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (capacity + 1) ∧
        sf.readReg64 .x1 = s0.readReg64 .x23 ∧ heapU64LoopStable s0 sf ∧
        ∃ data : BitVec 64, sf.readReg64 .x24 = data ∧ data ≠ 0#64 ∧
          16 ∣ data.toNat ∧ data.toNat + 8 * max (2 * capacity) 4 < 2^64 ∧
          MallocngCallAccounting 16
            (MallocngStepBound (heapU64GrowOomRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ heapU64LoopLocals s0.sp (p + BitVec.ofNat 64 consumed) data
              (max (2 * capacity) 4) (capacity + 1) remaining ∗
            inputBytes p (first :: tail) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data
              (8 * max (2 * capacity) 4, oldBs ++ unpack64 (BitVec.ofNat 64 value)) ∗
            MallocngPostEnv J γ A tp brkStart (heapU64GrowBudget capacity oldBs b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜HeapU64GrowthOom heapMpl J γ tp brkStart capacity b ivs s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl11.base + 656#64) hcl
  have hpref := SepWP.lift_noSyscalls
    (prog := heapPC11.rebase heapPl11.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapVecU64_pure_full_of_decode s0 first tail value consumed p oldData capacity capacity
      ho rfl (by omega) hb hpc hrun hsp hx8 hx22)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (heapPC11.rebase heapPl11.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x25 = BitVec.ofNat 64 value ∧
        sm.readReg64 .x22 = BitVec.ofNat 64 capacity ∧ heapU64ItemStable s0 sm)
        (heapU64LoopLocals s0.sp (p + BitVec.ofNat 64 consumed) oldData capacity capacity
          ((first :: tail).drop consumed).length ∗ inputBytes p (first :: tail)))
      (fun sf => ⌜HeapU64GrowthOom heapMpl J γ tp brkStart capacity b ivs s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hpref'
    (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      heapU64GrowOld J γ oldData capacity oldBs ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
    (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, h25m, h22m, hstablem⟩
  have hloopm := heapU64LoopStable_of_item hstablem
  have hspm := hloopm.1
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hloopm with ⟨_, _, _, _, _, _, _, _, _, _, hp⟩
    exact hp
  apply SepWP.done hpcm hrunm
  intro hclm
  have hg := heapVecU64_growCall_push hAlloc γ sm (BitVec.ofNat 64 value)
    (p + BitVec.ofNat 64 consumed) oldData p tp brkStart capacity
    ((first :: tail).drop consumed).length oldBs (first :: tail) b ivs hcap hreq hlen
    (by simp only [List.length_drop, List.length_cons] at hb ⊢; omega) hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) h22m h25m hclm
  refine SepWP.mono (SepWP.weaken_pre ?_ hg) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨h8f, h22f, h1f, hloopf, data, h24f, hne, halign, hwrap, haccount, hQ⟩
    refine ⟨h8f, h22f, ?_, heapU64LoopStable_trans hloopm hloopf,
      data, h24f, hne, halign, hwrap,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, ?_⟩
    · exact h1f.trans hloopm.2.2.2.2.1
    · simpa only [hspm, heapVecU8_postEnv_prefix J γ _ tp brkStart
        (heapU64GrowBudget capacity oldBs b) ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs hoom
    simp only [satisfies_pure_sepConj] at hoom ⊢
    exact ⟨heapU64GrowthOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps (heapOom_noOrphan_of_perm _ hvm.2.1) hoom.1, hoom.2⟩

end CaseStudies.AlloyRlp.Proofs
