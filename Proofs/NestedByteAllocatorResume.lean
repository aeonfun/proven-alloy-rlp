module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.NestedByteFinishResume
public import ProofLib.SepLogic.WP.StepsProcess
import all CaseStudies.AlloyRlp.Proofs.NestedByteFinishResume

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedBytePurePC42 [RlpTierCHeapPlaced] : Program := nestedBytePC42.withSvc noSyscalls

/- Recheck the existing instruction proofs under noSyscalls, then lift their
actual executions. Store-step rules abstract memory contents, so a bare
postcondition strengthening would not establish permission preservation. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 42).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("nestedBytePC42_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("nestedBytePurePC42_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains source) then continue
    liftTermElabM do
      let ci ← getConstInfo source
      forallTelescope ci.type fun xs ty => do
        let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
        let prog := lhs.getArg! 0
        let pc := lhs.getArg! 1
        let hsvc ← mkAppM ``ProofLib.fetch_withSvc #[prog, mkConst ``noSyscalls, pc]
        let prf ← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs]
        let value ← mkLambdaFVars xs prf
        let type ← inferType value
        addDecl (.thmDecl { name := target, levelParams := [], type, value })
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``nestedBytePC42 then some (.const ``nestedBytePurePC42 us)
      else if n == ``Syscall.standard then some (.const ``noSyscalls us)
      else if n.getPrefix == ns && n.getString!.startsWith "nestedBytePC42_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple
          (n.getString!.replace "nestedBytePC42_" "nestedBytePurePC42_")) us)
      else none
    | _ => none
  for suffix in ["alloc", "realloc"] do
    let source := ns ++ Name.mkSimple ("nestedByte_finish_" ++ suffix ++ "_ok")
    let target := ns ++ Name.mkSimple ("nestedByte_pure_finish_" ++ suffix ++ "_ok")
    let .thmInfo ci ← getConstInfo source | throwError "expected a checked theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

/-- The successful malloc epilogue also preserves VM state. This extra fact
is needed to carry the allocator's post-environment through the machine stores
to the finish-grow result, rather than silently changing its final-state index. -/
theorem nestedByte_finish_alloc_ok_preserved [RlpTierCHeapPlaced] (entry s0 : State)
    (out data : BitVec 64) (capacity : Nat) (hne : data ≠ 0#64)
    (hpc : s0.pc = nestedBytePl42.base + 100#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 capacity)
    (hx20 : s0.readReg64 .x20 = out) (hstable : nestedByteGrowStable entry s0) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf =>
          sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
            sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
          ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion s0.sp 32) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact nestedByte_pure_finish_alloc_ok entry s0 out data capacity hne
    hpc hrun hsp hx0 hx19 hx20 hstable

/-- The realloc epilogue has the same VM-preservation guarantee, including
when the allocator has moved the buffer. -/
theorem nestedByte_finish_realloc_ok_preserved [RlpTierCHeapPlaced] (entry s0 : State)
    (out data : BitVec 64) (capacity : Nat) (hne : data ≠ 0#64)
    (hpc : s0.pc = nestedBytePl42.base + 44#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 capacity)
    (hx20 : s0.readReg64 .x20 = out) (hstable : nestedByteGrowStable entry s0) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf =>
          sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
            sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
          ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion s0.sp 32) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact nestedByte_pure_finish_realloc_ok entry s0 out data capacity hne
    hpc hrun hsp hx0 hx19 hx20 hstable

/-- Reindex a genuine allocator post-environment through a pure-code tail.
This preserves the exact dynamic interval witness and no-orphan condition. -/
theorem nestedByte_postEnv_resume (J : MallocngIface) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 sm sf : State)
    (hproc : MallocngProcPreserved sm sf) (hbrk : sf.brk = sm.brk)
    (hperm : sf.mem.perm = sm.mem.perm) :
    MallocngPostEnv J γ A tp brkStart b ivs s0 sm ⊢
      MallocngPostEnv J γ A tp brkStart b ivs s0 sf := by
  unfold MallocngPostEnv
  refine Entails.sepExists_mono fun ivsf => ?_
  refine Entails.pure_left fun hn => Entails.pure_right ?_ ?_
  · simpa only [MallocngNoOrphanMappings, hperm] using hn
  · simp only [MallocngEnv, hproc.2.2.1, hproc.2.2.2.1, hbrk]
    exact Entails.refl _

/-- Instruction stores do not spend the allocator's mapping allowance. -/
theorem nestedByte_callAccounting_resume {s0 sm sf : State} {count bytes : Nat}
    (haccount : MallocngCallAccounting count bytes s0 sm)
    (hproc : MallocngProcPreserved sm sf) (hperm : sf.mem.perm = sm.mem.perm) :
    MallocngCallAccounting count bytes s0 sf := by
  constructor
  · rcases haccount with ⟨hp, _⟩
    unfold MallocngProcPreserved at *
    simp_all
  · simpa only [MallocngMappedDelta, hperm] using haccount.2

/-- From the real malloc entry through finish-grow's successful return, with
the returned block, scratch, budget, and no-orphan environment all retained.
The allocator may still terminate in its exact OOM outcome. No final LR
preservation is required of malloc: finish-grow restores its saved LR. -/
theorem nestedByte_malloc_finish_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (out req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hx19 : s0.readReg64 .x19 = req) (hx20 : s0.readReg64 .x20 = out)
    (hlr : s0.readReg64 .lr = nestedBytePl42.base + 100#64)
    (hstable : nestedByteGrowStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
      (fun sf Q =>
        sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + req.toNat < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound req.toNat b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 32) ∗
            (J.Block γ data req.toNat ∗ memRegion data req.toNat) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜MallocngOomCond Syscall.standard req.toNat b.peakCount s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := s0.readReg64 .lr) hcl
  have hcall := tierCAllocator_malloc_cross (mpl := nestedMpl) hAlloc RlpTierCHeapPlaced.placeable γ
    (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall
    (x := (req, s0.sp, tp, brkStart, b, ivs))
    (F := memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec, hcl, hx0,
      Arm64.CType.SizeT, Arm64.CType.SemType.valWf, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec] at hm
  · intro sm hpcm hrunm hspm hcsm
    simp only [MultiPlacedLib.withCodeLoaded]
    rw [heapVecU8_malloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ hreq]
    simp only [sepConj_assoc]
    apply SepWP.pure_elim
    rintro ⟨⟨hne, halign, hwrap⟩, haccount⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hstablem := nestedByteGrowStable_trans hstable
      (heapVecU8_allocator_return_stable hcsm haccount.1)
    have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have h19 : sm.readReg64 .x19 = BitVec.ofNat 64 req.toNat := by
      simpa using hcsm.1.trans hx19
    have h20 : sm.readReg64 .x20 = out := hcsm.2.1.trans hx20
    apply MultiPlacedLib.sepWP_of_other_block (j := 42) (by decide) hclm
    have hepi := nestedByte_finish_alloc_ok_preserved entry sm out (sm.readReg64 .x0)
      req.toNat hne (hpcm.trans hlr) hrunm hspal rfl h19 h20 hstablem
    have hepi' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
          sf.sp = sm.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
          ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 req.toNat) ∗ memRegion sm.sp 32)) :=
      SepWP.mono hepi (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_
      (SepWP.frame_sepPost hepi'
        (F := (J.Block γ (sm.readReg64 .x0) req.toNat ∗
          memRegion (sm.readReg64 .x0) req.toNat) ∗
          MallocngPostEnv J γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
            tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sm ∗
          stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · rw [hspm]
      sep_entail
    · intro sf Pf hpcf hrunf hpost
      rcases hpost with ⟨⟨hvm, hspf, hcsf, hlrf, hprocf⟩, hQ⟩
      have htail : MallocngProcPreserved sm sf := by
        have hprocm : MallocngProcPreserved entry sm := by
          rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, hp⟩
          exact hp
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨hspm ▸ hspf, hcsf, hlrf, hprocf, sm.readReg64 .x0,
        hne, halign, hwrap,
        nestedByte_callAccounting_resume haccount htail hvm.2.1, ?_⟩
      simp only [hspm, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hQ
      have henv := nestedByte_postEnv_resume J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sm sf
        htail hvm.2.2.1 hvm.2.1
      have hout := sepConj_mono_right
        (P := (out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
          ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 32)
        (sepConj_mono_right
          (P := J.Block γ (sm.readReg64 .x0) req.toNat ∗ memRegion (sm.readReg64 .x0) req.toNat)
          (sepConj_mono_left (Q := stackFrameAt s0.sp mallocngStackBytes) henv))
      exact Entails.trans hQ (by simpa only [sepConj_assoc] using hout)
  · intro R sf hs hm
    exact Satisfies.drop_mid (F := memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
      (by simpa [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec, hreq,
        sepConj_assoc] using hm)

/-- The repeated-growth twin: the actual realloc entry consumes the old
partly initialized block, and finish-grow returns the new block and preserved
prefix. Accounting includes the upstream alignment allowance even for u8. -/
theorem nestedByte_realloc_finish_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (out oldData req tp brkStart : BitVec 64)
    (capacity : Nat) (oldBs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedMpl.base 30) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = oldData)
    (hx1 : s0.readReg64 .x1 = req)
    (hx19 : s0.readReg64 .x19 = req) (hx20 : s0.readReg64 .x20 = out)
    (hlr : s0.readReg64 .lr = nestedBytePl42.base + 44#64)
    (hstable : nestedByteGrowStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let kept := oldBs.take req.toNat
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
      (fun sf Q =>
        sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + req.toNat < 2^64 ∧ kept.length ≤ req.toNat ∧
          MallocngCallAccounting 16
            (MallocngStepBound (req.toNat + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 32) ∗
            (MallocngInitBlock J γ).interp data (req.toNat, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (capacity, oldBs)) req.toNat b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf =>
        ⌜MallocngOomCond Syscall.standard (req.toNat + MaxAlignedAllocAlign)
          b.peakCount s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := s0.readReg64 .lr) hcl
  have hcall := tierCAllocator_realloc_cross (mpl := nestedMpl) hAlloc RlpTierCHeapPlaced.placeable γ
    (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall
    (x := (oldData, req, s0.sp, some (capacity, oldBs), tp, brkStart, b, ivs))
    (F := memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec, hcl, hx0, hx1,
      Arm64.CType.SizeT, Arm64.CType.SemType.valWf,
      Arm64.CType.OptOwn, Arm64.CType.CondOwn, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec] at hm
  · intro sm hpcm hrunm hspm hcsm
    simp only [MultiPlacedLib.withCodeLoaded]
    rw [heapVecU8_realloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hreq]
    simp only [sepConj_assoc, Option.map_some, Option.getD_some]
    apply SepWP.pure_elim
    rintro ⟨⟨hne, halign, hwrap, hkept⟩, haccount⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hstablem := nestedByteGrowStable_trans hstable
      (heapVecU8_allocator_return_stable hcsm haccount.1)
    have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have h19 : sm.readReg64 .x19 = BitVec.ofNat 64 req.toNat := by
      simpa using hcsm.1.trans hx19
    have h20 : sm.readReg64 .x20 = out := hcsm.2.1.trans hx20
    apply MultiPlacedLib.sepWP_of_other_block (j := 42) (by decide) hclm
    have hepi := nestedByte_finish_realloc_ok_preserved entry sm out (sm.readReg64 .x0)
      req.toNat hne (hpcm.trans hlr) hrunm hspal rfl h19 h20 hstablem
    have hepi' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
          sf.sp = sm.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
          ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 req.toNat) ∗ memRegion sm.sp 32)) :=
      SepWP.mono hepi (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_
      (SepWP.frame_sepPost hepi'
        (F := (MallocngInitBlock J γ).interp (sm.readReg64 .x0)
          (req.toNat, oldBs.take req.toNat) ∗
          MallocngPostEnv J γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
            tp brkStart (mallocngReallocBudget true (some (capacity, oldBs)) req.toNat b)
            ivs s0 sm ∗ stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · rw [hspm]
      dsimp only [MallocngInitBlock]
      sep_entail
    · intro sf Pf hpcf hrunf hpost
      rcases hpost with ⟨⟨hvm, hspf, hcsf, hlrf, hprocf⟩, hQ⟩
      have htail : MallocngProcPreserved sm sf := by
        have hprocm : MallocngProcPreserved entry sm := by
          rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, hp⟩
          exact hp
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨hspm ▸ hspf, hcsf, hlrf, hprocf, sm.readReg64 .x0,
        hne, halign, hwrap, hkept,
        nestedByte_callAccounting_resume haccount htail hvm.2.1, ?_⟩
      simp only [hspm, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hQ
      have henv := nestedByte_postEnv_resume J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart (mallocngReallocBudget true (some (capacity, oldBs)) req.toNat b)
        ivs s0 sm sf htail hvm.2.2.1 hvm.2.1
      have hout := sepConj_mono_right
        (P := (out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
          ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 32)
        (sepConj_mono_right
          (P := (MallocngInitBlock J γ).interp (sm.readReg64 .x0)
            (req.toNat, oldBs.take req.toNat))
          (sepConj_mono_left (Q := stackFrameAt s0.sp mallocngStackBytes) henv))
      exact Entails.trans hQ (by simpa only [sepConj_assoc] using hout)
  · intro R sf hs hm
    exact Satisfies.drop_mid (F := memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
      (by simpa [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec, hreq,
        sepConj_assoc] using hm)

end CaseStudies.AlloyRlp.Proofs
