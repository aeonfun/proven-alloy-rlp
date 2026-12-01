module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorItem
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Budget
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Item

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``heapPC12 then some (.const ``heapPurePC12 us)
      else if n == ``Syscall.standard then some (.const ``noSyscalls us)
      else if n.getPrefix == ns && n.getString!.startsWith "heapPC12_" then
        some (.const (ns ++ Name.mkSimple
          (n.getString!.replace "heapPC12_" "heapPurePC12_")) us)
      else none
    | _ => none
  let .thmInfo ci ← getConstInfo ``heapVecU8_item | throwError "expected checked proof"
  liftTermElabM do
    addDecl (.thmDecl {
      name := ns ++ `heapVecU8_pure_item
      levelParams := ci.levelParams
      type := translate ci.type
      value := translate ci.value })

/-- Owned decoder locals, original item input, complete initialized vector
prefix and spare bytes, plus both growth frames and allocator scratch. -/
def heapU8LoopMemory (h : HeapContext) (sp p data : BitVec 64) (capacity : Nat)
    (bs : List (BitVec 8)) (bytes : List UInt8) : SepProp :=
  heapU8LoopLocals sp p data capacity bs.length bytes.length ∗
    pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
    memRegion (sp - 64#64) 64 ∗ memRegion (sp - 96#64) 32 ∗
    (MallocngInitBlock h.iface h.γ).interp data (capacity, bs) ∗
    stackFrameAt (sp - 96#64) mallocngStackBytes

def heapU8LoopStable (s0 sf : State) : Prop :=
  sf.readReg64 .x19 = s0.readReg64 .x19 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .fp = s0.readReg64 .fp ∧ heapU8CleanupStable s0 sf

theorem heapU8LoopStable_trans {s0 sm sf : State}
    (hm : heapU8LoopStable s0 sm) (hf : heapU8LoopStable sm sf) :
    heapU8LoopStable s0 sf :=
  ⟨hf.1.trans hm.1, hf.2.1.trans hm.2.1, hf.2.2.1.trans hm.2.2.1,
    heapU8CleanupStable_trans hm.2.2.2 hf.2.2.2⟩

theorem heapU8LoopStable_of_item {s0 sf : State} (hs : heapU8ItemStable s0 sf) :
    heapU8LoopStable s0 sf := by
  have hc := heapU8CleanupStable_of_item hs
  rcases hs with ⟨_, _, _, _, h19, _, _, h23, _, _, _, _, hfp, _⟩
  exact ⟨h19, h23, hfp, hc⟩

/-- A pure machine prefix introduces no orphan mappings. -/
theorem heapVecU8_env_to_post (J : MallocngIface) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s0 sf : State)
    (hp : MallocngProcPreserved s0 sf) (hb : sf.brk = s0.brk)
    (hm : sf.mem.perm = s0.mem.perm) :
    MallocngEnv J γ A tp brkStart b ivs s0 ⊢
      MallocngPostEnv J γ A tp brkStart b ivs s0 sf := by
  have hn : MallocngNoOrphanMappings ivs ivs s0.mem sf.mem := by
    intro a hf ho
    rcases ho with ho | ho
    · rw [hm] at hf
      simp_all
    · exact ho
  unfold MallocngPostEnv
  apply Entails.trans (Entails.pure_right hn
    (Entails.of_eq (heapVecU8_env_prefix J γ A tp brkStart b ivs s0 sf hp hb)))
  exact Entails.sepExists_intro
    (P := fun ivsf => ⌜MallocngNoOrphanMappings ivs ivsf s0.mem sf.mem⌝ ∗
      MallocngEnv J γ A tp brkStart b ivsf sf) ivs

/-- One complete canonical item iteration with any positive existing
capacity. Both the ordinary store and real realloc path obey the original
budget envelope; terminal OOM includes the actual reachable allocator entry. -/
theorem heapVecU8_allocated_step [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat) (hn : n < 2^59)
    (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (s0 : State) (value : UInt8) (rest : List UInt8) (p data : BitVec 64)
    (capacity : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hroom : bs.length ≤ capacity)
    (hshape : capacity ≤ 2 * bs.length + 8) (hitem : bs.length < n)
    (hbudget : HeapBudgetPost h n capacity b)
    (hwf : (MallocngInitBlock h.iface h.γ).pureWf data (capacity, bs))
    (hb : (heapU8Wire value ++ rest).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8Wire value ++ rest).length)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 bs.length)
    (hx1 : s0.readReg64 .x1 = s0.readReg64 .x23)
    (hx2 : s0.readReg64 .x2 = s0.readReg64 .x22)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none))
      (heapPl12.base + (if rest.length = 0 then 576#64 else 380#64)) s0
      (heapU8LoopMemory h s0.sp p data capacity bs (heapU8Wire value ++ rest) ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 rest.length ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (bs.length + 1) ∧ heapU8LoopStable s0 sf ∧ HeapU8LoopRegs s0 sf ∧
        ∃ (data' : BitVec 64) (capacity' : Nat) (b' : MallocngBudget),
          0 < capacity' ∧ bs.length + 1 ≤ capacity' ∧
          capacity' ≤ 2 * (bs.length + 1) + 8 ∧ capacity' ≤ heapMaxRequest n ∧
          HeapBudgetPost h n capacity' b' ∧
          (MallocngInitBlock h.iface h.γ).pureWf data'
            (capacity', bs ++ [value.toBitVec]) ∧
          (Q ⊢ heapU8LoopMemory h s0.sp
            (p + BitVec.ofNat 64 (heapU8Wire value).length) data' capacity'
            (bs ++ [value.toBitVec]) rest ∗
            pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec) ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart b' ivs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h n s0 sf ivs⌝) := by
  dsimp only
  have hcap : capacity < 2^62 := by omega
  have hreq : max (2 * capacity) 8 ≤ heapMaxRequest n := by
    unfold heapMaxRequest
    omega
  by_cases heq : bs.length = capacity
  · have hg := heapVecU8_item_realloc_push hAlloc h.γ s0 value p data h.tp h.brkStart
      capacity bs rest b ivs hpos hcap (Nat.le_trans hreq hmax) heq hb hpc hrun hsp
      (by simpa only [heq] using hx21) hx8 hcl
    dsimp only at hg
    refine SepWP.mono (SepWP.weaken_pre ?_ hg) ?_ ?_
    · unfold heapU8LoopMemory
      apply Entails.trans (Entails.pure_right hwf (Entails.refl _))
      dsimp only [MallocngInitBlock]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨h8f, h21f, h19f, h23f, hfpf, hstablef, hpushregs, data',
        hne, halign, hwrap, haccount, hQ⟩
      have hnew : bs.length + 1 ≤ max (2 * capacity) 8 ∧
          max (2 * capacity) 8 ≤ 2 * (bs.length + 1) + 8 := by omega
      refine ⟨h8f, by simpa only [heq] using h21f,
        ⟨h19f, h23f, hfpf, hstablef⟩, heapU8LoopRegs_of_push hpushregs hx1 hx2, data', max (2 * capacity) 8,
        mallocngReallocBudget true (some (capacity, bs)) (max (2 * capacity) 8) b,
        by omega, hnew.1, hnew.2, hreq,
        heapBudgetPost_realloc h n capacity (max (2 * capacity) 8) bs b hpos
          (by omega) (by unfold heapMaxRequest; omega) hreq hbudget,
        ⟨hne, halign, hwrap, by simp only [List.length_append, List.length_singleton]; omega⟩,
        ?_⟩
      apply Entails.trans hQ
      unfold heapU8LoopMemory
      rw [List.map_append, pointsToBytesRO_append]
      simp only [List.length_map, List.length_append, List.length_singleton, heq]
      sep_entail
    · intro sf R hs ho
      simp only [satisfies_pure_sepConj] at ho ⊢
      exact ⟨heapU8GrowthOom_export_realloc hreq
        hbudget.2.2.2.1 hbudget.2.2.2.2.2 ho.1, ho.2⟩
  · have hroom' : bs.length < capacity := by omega
    have hi := SepWP.lift_noSyscalls
      (prog := heapPC12.rebase heapPl12.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (heapVecU8_pure_item value rest p data capacity bs.length s0 hroom' (by omega)
        hb hpc hrun hsp hx8 hx21)
    have hi' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
          sf.readReg64 .x8 = BitVec.ofNat 64 rest.length ∧
          sf.readReg64 .x21 = BitVec.ofNat 64 (bs.length + 1) ∧ heapU8ItemStable s0 sf)
          (heapU8LoopLocals s0.sp (p + BitVec.ofNat 64 (heapU8Wire value).length)
            data capacity (bs.length + 1) rest.length ∗
            pointsToBytesRO p ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
            pointsToBytes (data + BitVec.ofNat 64 bs.length) [value.toBitVec])) :=
      SepWP.mono hi (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    have hsplit : capacity - bs.length = 1 + (capacity - (bs.length + 1)) := by omega
    have haddr : data + BitVec.ofNat 64 bs.length + 1#64 =
        data + BitVec.ofNat 64 (bs.length + 1) := by bv_arith
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hi'
      (F := h.iface.Block h.γ data capacity ∗ pointsToBytes data bs ∗
        memRegion (data + BitVec.ofNat 64 (bs.length + 1)) (capacity - (bs.length + 1)) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes ∗
        MallocngEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
          h.tp h.brkStart b ivs s0))) ?_
    · unfold heapU8LoopMemory
      dsimp only [MallocngInitBlock]
      rw [hsplit, memRegion_split (data + BitVec.ofNat 64 bs.length) 1
        (capacity - (bs.length + 1)) (by omega), haddr]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨⟨hvm, h8f, h21f, hstable⟩, hQ⟩
      have hstable' := heapU8LoopStable_of_item hstable
      have hproc := hstable'.2.2.2.2.2.2.2.2.2.2
      have hregs : HeapU8LoopRegs s0 sf := by
        rcases hstable with ⟨_, _, h1, h2, _, h20, _⟩
        exact ⟨h20, h1, h2⟩
      refine ⟨h8f, h21f, hstable', hregs, data, capacity, b,
        hpos, by omega, by omega, by unfold heapMaxRequest; omega, hbudget,
        ⟨hwf.1, hwf.2.1, hwf.2.2.1,
          by simp only [List.length_append, List.length_singleton]; omega⟩, ?_⟩
      apply Entails.trans hQ
      have he := heapVecU8_env_to_post h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        h.tp h.brkStart b ivs s0 sf hproc hvm.2.2.1 hvm.2.1
      refine Entails.trans ?_ (sepConj_mono_right
        (P := heapU8LoopMemory h s0.sp (p + BitVec.ofNat 64 (heapU8Wire value).length)
          data capacity (bs ++ [value.toBitVec]) rest)
        (sepConj_mono_right (P := pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec)) he))
      unfold heapU8LoopMemory
      dsimp only [MallocngInitBlock]
      rw [pointsToBytes_append, List.map_append, pointsToBytesRO_append]
      simp only [List.length_append, List.length_singleton, List.length_map]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
