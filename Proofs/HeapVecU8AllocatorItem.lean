module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPush
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8ItemGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/- Recheck the canonical item prefix with noSyscalls before lifting its
actual execution. Allocation itself always uses the standard supervisor. -/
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
  let .thmInfo ci ← getConstInfo ``heapVecU8_item_grow | throwError "expected checked proof"
  liftTermElabM do
    addDecl (.thmDecl {
      name := ns ++ `heapVecU8_pure_item_grow
      levelParams := ci.levelParams
      type := translate ci.type
      value := translate ci.value })

/-- Decode a canonical child at a full vector, perform real malloc,
store its pending byte, and resume the loop or EOF with exact ownership and
an actual reachable allocator-entry OOM witness. -/
theorem heapVecU8_item_malloc_push [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (s0 : State) (value : UInt8) (cursor oldData tp brkStart : BitVec 64)
    (rest : List UInt8) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hb : (heapU8Wire value ++ rest).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx21 : s0.readReg64 .x21 = 0#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8Wire value ++ rest).length)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none))
      (heapPl12.base + (if rest.length = 0 then 576#64 else 380#64)) s0
      (heapU8LoopLocals s0.sp cursor oldData 0 0 (heapU8Wire value ++ rest).length ∗
        pointsToBytesRO cursor ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 rest.length ∧ sf.readReg64 .x21 = 1#64 ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        heapU8CleanupStable s0 sf ∧ HeapU8PushRegs s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 8 < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound 8 b.peakCount) s0 sf ∧
          (Q ⊢ heapU8LoopLocals s0.sp (cursor + BitVec.ofNat 64 (heapU8Wire value).length) data 8 1 rest.length ∗
            pointsToBytesRO cursor ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngInitBlock J γ).interp data (8, [value.toBitVec]) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true 8 b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜HeapU8GrowthOom heapMpl J γ tp brkStart 8 b ivs s0 sf⌝) := by
  dsimp only
  have hrest : rest.length < 2^64 := by
    simp only [List.length_append] at hb
    omega
  have hp := SepWP.lift_noSyscalls
    (prog := heapPC12.rebase heapPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapVecU8_pure_item_grow value rest cursor oldData 0 s0 hb hpc hrun hsp hx8 hx21)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (heapPC12.rebase heapPl12.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x8 = BitVec.ofNat 64 0 ∧
        sm.readReg64 .x21 = BitVec.ofNat 64 0 ∧
        sm.readReg64 .x24 = BitVec.ofNat 64 value.toNat ∧ heapU8ItemStable s0 sm)
        (heapU8LoopLocals s0.sp (cursor + BitVec.ofNat 64 (heapU8Wire value).length)
          oldData 0 0 rest.length ∗
          pointsToBytesRO cursor ((heapU8Wire value ++ rest).map UInt8.toBitVec))) :=
    SepWP.mono (heapVecU8_with_steps hp)
      (fun _ _ _ _ h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 340#64) hcl
  refine SepWP.bind_sepPost (SepWP.mono hp' (fun _ _ _ _ h => h))
    (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 96#64) mallocngStackBytes) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, h8m, h21m, h24m, hstablem⟩
  have hcleanupm := heapU8CleanupStable_of_item hstablem
  have hspm := hcleanupm.1
  have hprocm := hcleanupm.2.2.2.2.2.2.2
  apply SepWP.done hpcm hrunm
  intro hclm
  have hg := heapVecU8_growCall_malloc_push hAlloc γ sm value
    (cursor + BitVec.ofNat 64 (heapU8Wire value).length) oldData cursor tp brkStart
    rest.length (heapU8Wire value ++ rest) b ivs hrest
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) h21m h24m hclm
  dsimp only at hg
  refine SepWP.mono (SepWP.weaken_pre ?_ hg) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨h8f, h21f, h19f, h23f, hfpf, hcleanupf, hpushregs, data,
      hne, halign, hwrap, haccount, hQ⟩
    have hregs : sm.readReg64 .x19 = s0.readReg64 .x19 ∧
        sm.readReg64 .x23 = s0.readReg64 .x23 ∧
        sm.readReg64 .fp = s0.readReg64 .fp := by
      rcases hstablem with ⟨_, _, _, _, h19, _, _, h23, _, _, _, _, hfp, _⟩
      exact ⟨h19, h23, hfp⟩
    have hreturnregs : HeapU8PushRegs s0 sf := by
      rcases hstablem with ⟨_, _, _, _, _, h20, h22, h23, _⟩
      exact heapU8PushRegs_prefix hpushregs h20 h23 h22
    refine ⟨h8f, h21f, h19f.trans hregs.1, h23f.trans hregs.2.1,
      hfpf.trans hregs.2.2, heapU8CleanupStable_trans hcleanupm hcleanupf, hreturnregs,
      data, hne, halign, hwrap,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, ?_⟩
    simpa only [hspm, heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngAllocBudget true 8 b) ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨heapU8GrowthOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps (heapOom_noOrphan_of_perm _ hvm.2.1) ho.1, ho.2⟩

/-- Decode a canonical child at a full vector, perform real realloc,
store its pending byte, and resume the loop or EOF with exact ownership and
an actual reachable allocator-entry OOM witness. -/
theorem heapVecU8_item_realloc_push [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (s0 : State) (value : UInt8) (cursor oldData tp brkStart : BitVec 64)
    (capacity : Nat) (oldBs : List (BitVec 8)) (rest : List UInt8) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^62)
    (hreq : max (2 * capacity) 8 ≤ MallocngMaxAllocSize)
    (hlen : oldBs.length = capacity) (hb : (heapU8Wire value ++ rest).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 capacity)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8Wire value ++ rest).length)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none))
      (heapPl12.base + (if rest.length = 0 then 576#64 else 380#64)) s0
      (heapU8LoopLocals s0.sp cursor oldData capacity capacity (heapU8Wire value ++ rest).length ∗
        pointsToBytesRO cursor ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 rest.length ∧ sf.readReg64 .x21 = BitVec.ofNat 64 (capacity + 1) ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        heapU8CleanupStable s0 sf ∧ HeapU8PushRegs s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + max (2 * capacity) 8 < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound (max (2 * capacity) 8 + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢ heapU8LoopLocals s0.sp (cursor + BitVec.ofNat 64 (heapU8Wire value).length) data (max (2 * capacity) 8) (capacity + 1) rest.length ∗
            pointsToBytesRO cursor ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngInitBlock J γ).interp data (max (2 * capacity) 8, oldBs ++ [value.toBitVec]) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngReallocBudget true (some (capacity, oldBs)) (max (2 * capacity) 8) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜HeapU8GrowthOom heapMpl J γ tp brkStart (max (2 * capacity) 8 + MaxAlignedAllocAlign) b ivs s0 sf⌝) := by
  dsimp only
  have hrest : rest.length < 2^64 := by
    simp only [List.length_append] at hb
    omega
  have hp := SepWP.lift_noSyscalls
    (prog := heapPC12.rebase heapPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapVecU8_pure_item_grow value rest cursor oldData capacity s0 hb hpc hrun hsp hx8 hx21)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (heapPC12.rebase heapPl12.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x8 = BitVec.ofNat 64 capacity ∧
        sm.readReg64 .x21 = BitVec.ofNat 64 capacity ∧
        sm.readReg64 .x24 = BitVec.ofNat 64 value.toNat ∧ heapU8ItemStable s0 sm)
        (heapU8LoopLocals s0.sp (cursor + BitVec.ofNat 64 (heapU8Wire value).length)
          oldData capacity capacity rest.length ∗
          pointsToBytesRO cursor ((heapU8Wire value ++ rest).map UInt8.toBitVec))) :=
    SepWP.mono (heapVecU8_with_steps hp)
      (fun _ _ _ _ h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 340#64) hcl
  refine SepWP.bind_sepPost (SepWP.mono hp' (fun _ _ _ _ h => h))
    (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
      ⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
      (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 96#64) mallocngStackBytes) (by dsimp only [MallocngInitBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, h8m, h21m, h24m, hstablem⟩
  have hcleanupm := heapU8CleanupStable_of_item hstablem
  have hspm := hcleanupm.1
  have hprocm := hcleanupm.2.2.2.2.2.2.2
  apply SepWP.done hpcm hrunm
  intro hclm
  have hg := heapVecU8_growCall_realloc_push hAlloc γ sm value
    (cursor + BitVec.ofNat 64 (heapU8Wire value).length) oldData cursor tp brkStart
    capacity rest.length oldBs (heapU8Wire value ++ rest) b ivs hpos hcap hreq hlen hrest
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) h21m h24m hclm
  dsimp only at hg
  refine SepWP.mono (SepWP.weaken_pre ?_ hg) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    dsimp only [MallocngInitBlock]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨h8f, h21f, h19f, h23f, hfpf, hcleanupf, hpushregs, data,
      hne, halign, hwrap, haccount, hQ⟩
    have hregs : sm.readReg64 .x19 = s0.readReg64 .x19 ∧
        sm.readReg64 .x23 = s0.readReg64 .x23 ∧
        sm.readReg64 .fp = s0.readReg64 .fp := by
      rcases hstablem with ⟨_, _, _, _, h19, _, _, h23, _, _, _, _, hfp, _⟩
      exact ⟨h19, h23, hfp⟩
    have hreturnregs : HeapU8PushRegs s0 sf := by
      rcases hstablem with ⟨_, _, _, _, _, h20, h22, h23, _⟩
      exact heapU8PushRegs_prefix hpushregs h20 h23 h22
    refine ⟨h8f, h21f, h19f.trans hregs.1, h23f.trans hregs.2.1,
      hfpf.trans hregs.2.2, heapU8CleanupStable_trans hcleanupm hcleanupf, hreturnregs,
      data, hne, halign, hwrap,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, ?_⟩
    simpa only [hspm, heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngReallocBudget true (some (capacity, oldBs)) (max (2 * capacity) 8) b) ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨heapU8GrowthOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps (heapOom_noOrphan_of_perm _ hvm.2.1) ho.1, ho.2⟩

end CaseStudies.AlloyRlp.Proofs
