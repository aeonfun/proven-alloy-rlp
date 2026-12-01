module

public import CaseStudies.AlloyRlp.Proofs.NestedByteAllocatorFinish
import all CaseStudies.AlloyRlp.Proofs.NestedByteGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedBytePurePC41 [RlpTierCHeapPlaced] : Program := nestedBytePC41.withSvc noSyscalls

/- Only the allocation-free prologue and return of grow_one are translated.
The intervening finish-grow call uses the actual standard-SVC allocator proof. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 24).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("nestedBytePC41_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("nestedBytePurePC41_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains source) then continue
    liftTermElabM do
      let ci ← getConstInfo source
      forallTelescope ci.type fun xs ty => do
        let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
        let hsvc ← mkAppM ``ProofLib.fetch_withSvc
          #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
        let value ← mkLambdaFVars xs
          (← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs])
        addDecl (.thmDecl { name := target, levelParams := [], type := ← inferType value, value })
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``nestedBytePC41 then some (.const ``nestedBytePurePC41 us)
      else if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if n.getPrefix == ns && n.getString!.startsWith "nestedBytePC41_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple
          (n.getString!.replace "nestedBytePC41_" "nestedBytePurePC41_")) us)
      else none
    | _ => none
  for suffix in ["enter", "return"] do
    let source := ns ++ Name.mkSimple ("nestedByte_grow_" ++ suffix)
    let target := ns ++ Name.mkSimple ("nestedByte_pure_grow_" ++ suffix)
    let .thmInfo ci ← getConstInfo source | throwError "{source}: expected a checked theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

/-- Grow-one's real prologue preserves the reviewed VM resource domain. -/
theorem nestedByte_grow_enter_preserved [RlpTierCHeapPlaced] (s0 : State)
    (vec data : BitVec 64) (capacity : Nat) (hcap : capacity < 2^62)
    (hpc : s0.pc = nestedBytePl41.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec) :
    SepWP (nestedBytePC41.rebase nestedBytePl41.base (fun _ => none)) nestedBytePl42.base s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 64#64) 64)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf =>
          sf.sp = s0.sp - 64#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
          sf.readReg64 .lr = nestedBytePl41.base + 52#64 ∧
          sf.readReg64 .x0 = s0.sp - 56#64 ∧
          sf.readReg64 .x1 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x2 = data ∧
          sf.readReg64 .x3 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x19 = vec ∧
          sf.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          nestedByteGrowStable s0 sf)
          ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 32 ∗ nestedByteGrowSaved (s0.sp - 64#64) s0) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact nestedByte_pure_grow_enter s0 vec data capacity hcap hpc hrun hsp hx0

/-- Grow-one's actual stores and frame pop preserve permissions and break,
so the allocator post-environment survives the updated RawVec writeback. -/
theorem nestedByte_grow_return_preserved [RlpTierCHeapPlaced] (entry s0 : State)
    (vec oldData data : BitVec 64) (capacity newCapacity : Nat)
    (hpc : s0.pc = nestedBytePl41.base + 52#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx19 : s0.readReg64 .x19 = vec)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 newCapacity)
    (hstable : nestedByteGrowStable entry s0) :
    SepWP (nestedBytePC41.rebase nestedBytePl41.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion s0.sp 8 ∗ ((s0.sp + 8#64) ↦₆₄ 0#64) ∗
        ((s0.sp + 16#64) ↦₆₄ data) ∗
        ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ nestedByteGrowSaved s0.sp entry)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf =>
          sf.sp = s0.sp + 64#64 ∧ CalleeSavedPreserved entry sf ∧
            sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
          ((vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion s0.sp 64) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact nestedByte_pure_grow_return entry s0 vec oldData data capacity newCapacity
    hpc hrun hsp hx19 hx20 hstable

/-- Framed sequencing for an existential, state-indexed allocator post.
The intermediate context is passed linearly to the continuation. -/
theorem nestedByte_seq_frame {prog : Program} {mid target : BitVec 64} {s0 : State}
    {P F : SepProp} {post next : State → SepProp → Prop} {oom : State → SepProp}
    (hfirst : SepWP prog mid s0 P post oom)
    (hnext : ∀ sm Q, sm.pc = mid → sm.status = .Running → post sm Q →
      SepWP prog target sm (Q ∗ F) next oom) :
    SepWP prog target s0 (P ∗ F) next oom := by
  unfold SepWP at hfirst hnext ⊢
  intro R hm
  rw [sepConj_assoc] at hm
  refine reaches_pc_seq (hfirst (F ∗ R) hm) ?_
    (fun _ _ ho => Satisfies.drop_mid ho)
  intro sm hpc hrun ⟨Q, hmem, hp⟩
  exact hnext sm Q hpc hrun hp R (by simpa only [sepConj_assoc] using hmem)

/-- Whole first growth from grow-one's actual entry to its caller. The
allocator returns through both saved frames before the RawVec is rewritten;
the exact OOM condition remains indexed by the original grow-one entry. -/
theorem nestedByte_grow_malloc [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (vec oldData tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = nestedBytePl41.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedBytePC41.rebase nestedBytePl41.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((vec ↦₆₄ 0#64) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 8 < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound 8 b.peakCount) s0 sf ∧
          (Q ⊢
            (vec ↦₆₄ 8#64) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (J.Block γ data 8 ∗ memRegion data 8) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true 8 b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom 8 b.peakCount s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl42.base) hcl
  have hp := nestedByte_grow_enter_preserved s0 vec oldData 0 (by decide) hpc hrun hsp hx0
  have hp' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedBytePC41.rebase nestedBytePl41.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 64#64 ∧ sm.readReg64 .fp = s0.sp - 32#64 ∧
        sm.readReg64 .lr = nestedBytePl41.base + 52#64 ∧ sm.readReg64 .x0 = s0.sp - 56#64 ∧
        sm.readReg64 .x1 = 0#64 ∧ sm.readReg64 .x2 = oldData ∧
        sm.readReg64 .x3 = 8#64 ∧ sm.readReg64 .x19 = vec ∧
        sm.readReg64 .x20 = 8#64 ∧ nestedByteGrowStable s0 sm)
        ((vec ↦₆₄ 0#64) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
          memRegion (s0.sp - 64#64) 32 ∗ nestedByteGrowSaved (s0.sp - 64#64) s0))
      (fun sf => ⌜NestedOuterGrowthOom 8 b.peakCount s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hp)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hp'
    (F := memRegion (s0.sp - 96#64) 32 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
    (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h1m, h2m, h3m, h19m, h20m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hframe : sm.sp - 32#64 = s0.sp - 96#64 := by rw [hspm]; bv_arith
  have hsplit : memRegion (s0.sp - 64#64) 32 =
      memRegion (s0.sp - 64#64) 8 ∗ memRegion (s0.sp - 56#64) 24 := by
    rw [show (32 : Nat) = 8 + 24 by decide,
      memRegion_split (s0.sp - 64#64) 8 24 (by decide)]
    congr 2
    bv_arith
  apply MultiPlacedLib.sepWP_of_other_block (j := 42) (by decide) hclm
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl41.base + 52#64) hclm
  have hf := nestedByte_finish_malloc hAlloc γ sm (s0.sp - 56#64) tp brkStart 8 b ivs
    (by decide) (by decide) (by decide) hpcm hrunm hspal h0m h1m h3m hclm
  rw [hlrm] at hf
  refine SepWP.weaken_pre ?_ (nestedByte_seq_frame
    (F := (vec ↦₆₄ 0#64) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
      memRegion (s0.sp - 64#64) 8 ∗ nestedByteGrowSaved (s0.sp - 64#64) s0)
    (SepWP.mono hf (fun _ _ _ _ hp => hp) ?_) ?_)
  · rw [hsplit, hframe, ← nestedByte_env_prefix J γ _ tp brkStart b ivs s0 sm
      hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨nestedOuterGrowthOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps ho.1, ho.2⟩
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hlrf, hprocf, data, hne, halign, hwrap, haccount, hQ⟩
    apply SepWP.done hpcf hrunf
    intro hclf
    have hspaf : sf.spAligned = true := by simpa only [State.spAligned, hspf] using hspal
    have h19f : sf.readReg64 .x19 = vec := hcsf.1.trans h19m
    have h20f : sf.readReg64 .x20 = 8#64 := hcsf.2.1.trans h20m
    have hstablef := nestedByteGrowStable_trans hstablem
      (nestedByteGrowStable_of_calleeSaved hcsf hprocf)
    have hcell : s0.sp - 56#64 = sf.sp + 8#64 := by rw [hspf, hspm]; bv_arith
    apply MultiPlacedLib.sepWP_of_other_block (j := 41) (by decide) hclf
    have ht := nestedByte_grow_return_preserved s0 sf vec oldData data 0 8
      hpcf hrunf hspaf h19f h20f hstablef
    have ht' : SepWP _ _ _ _
        (sepPost (fun sg => ProofLib.NonSyscallPreserved sf sg ∧
          sg.sp = sf.sp + 64#64 ∧ CalleeSavedPreserved s0 sg ∧
          sg.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sg)
          ((vec ↦₆₄ 8#64) ∗ ((vec + 8#64) ↦₆₄ data) ∗ memRegion sf.sp 64)) :=
      SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht'
      (F := memRegion (sm.sp - 32#64) 32 ∗
        (J.Block γ data 8 ∗ memRegion data 8) ∗
        MallocngPostEnv J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart (mallocngAllocBudget true 8 b) ivs sm sf ∗
        stackFrameAt (sm.sp - 32#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · apply Entails.trans (sepConj_mono_left hQ)
      rw [hcell, hspf, hspm]
      sep_entail
    · intro sg Pg hpcg hrung hg
      rcases hg with ⟨⟨hvmt, hspg, hcsg, hlrg, hprocg⟩, hQg⟩
      have htail : MallocngProcPreserved sf sg := by
        have hfproc : MallocngProcPreserved s0 sf := by
          rcases hstablef with ⟨_, _, _, _, _, _, _, _, _, hp⟩
          exact hp
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨?_, hcsg, hlrg, hprocg, data, hne, halign, hwrap, ?_, ?_⟩
      · rw [hspg, hspf, hspm]
        bv_arith
      · exact nestedByte_callAccounting_prefix hprocm hvm.2.1
          (nestedByte_callAccounting_resume haccount htail hvmt.2.1)
      · have he := nestedByte_postEnv_resume J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart (mallocngAllocBudget true 8 b) ivs sm sf sg
          htail hvmt.2.2.1 hvmt.2.1
        rw [nestedByte_postEnv_prefix J γ _ tp brkStart
          (mallocngAllocBudget true 8 b) ivs s0 sm sg hvm.2.1] at he
        have he' := sepConj_mono_right
          (P := (vec ↦₆₄ 8#64) ∗ ((vec + 8#64) ↦₆₄ data) ∗ memRegion sf.sp 64)
          (sepConj_mono_right (P := memRegion (sm.sp - 32#64) 32)
            (sepConj_mono_right (P := J.Block γ data 8 ∗ memRegion data 8)
              (sepConj_mono_left
                (Q := stackFrameAt (sm.sp - 32#64) mallocngStackBytes) he)))
        apply Entails.trans hQg
        apply Entails.trans he'
        rw [hframe, hspf, hspm]
        sep_entail

/-- Whole nonempty growth, with the old initialized block consumed once and
its exact retained prefix returned after both frames have been restored. -/
theorem nestedByte_grow_realloc [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (vec oldData tp brkStart : BitVec 64) (capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^62)
    (hreq : max (2 * capacity) 8 ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedBytePl41.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 8
    let kept := oldBs.take newCapacity
    SepWP (nestedBytePC41.rebase nestedBytePl41.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + newCapacity < 2^64 ∧ kept.length ≤ newCapacity ∧
          MallocngCallAccounting 16
            (MallocngStepBound (newCapacity + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngInitBlock J γ).interp data (newCapacity, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (capacity, oldBs)) newCapacity b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom
        (newCapacity + MaxAlignedAllocAlign) b.peakCount s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl42.base) hcl
  have hp := nestedByte_grow_enter_preserved s0 vec oldData capacity hcap hpc hrun hsp hx0
  have hp' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedBytePC41.rebase nestedBytePl41.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 64#64 ∧ sm.readReg64 .fp = s0.sp - 32#64 ∧
        sm.readReg64 .lr = nestedBytePl41.base + 52#64 ∧ sm.readReg64 .x0 = s0.sp - 56#64 ∧
        sm.readReg64 .x1 = BitVec.ofNat 64 capacity ∧ sm.readReg64 .x2 = oldData ∧
        sm.readReg64 .x3 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
        sm.readReg64 .x19 = vec ∧ sm.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
        nestedByteGrowStable s0 sm)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
          memRegion (s0.sp - 64#64) 32 ∗ nestedByteGrowSaved (s0.sp - 64#64) s0))
      (fun sf => ⌜NestedOuterGrowthOom
        (max (2 * capacity) 8 + MaxAlignedAllocAlign) b.peakCount s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hp)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hp'
    (F := memRegion (s0.sp - 96#64) 32 ∗
      ⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
      (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
    (by dsimp only [MallocngInitBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h1m, h2m, h3m, h19m, h20m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hframe : sm.sp - 32#64 = s0.sp - 96#64 := by rw [hspm]; bv_arith
  have hsplit : memRegion (s0.sp - 64#64) 32 =
      memRegion (s0.sp - 64#64) 8 ∗ memRegion (s0.sp - 56#64) 24 := by
    rw [show (32 : Nat) = 8 + 24 by decide,
      memRegion_split (s0.sp - 64#64) 8 24 (by decide)]
    congr 2
    bv_arith
  apply MultiPlacedLib.sepWP_of_other_block (j := 42) (by decide) hclm
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl41.base + 52#64) hclm
  have hf := nestedByte_finish_realloc hAlloc γ sm (s0.sp - 56#64) oldData tp brkStart
    capacity (max (2 * capacity) 8) oldBs b ivs hpos (by omega) (by omega) (by omega) hreq
    hpcm hrunm hspal h0m h1m h2m h3m hclm
  rw [hlrm] at hf
  refine SepWP.weaken_pre ?_ (nestedByte_seq_frame
    (F := (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
      memRegion (s0.sp - 64#64) 8 ∗ nestedByteGrowSaved (s0.sp - 64#64) s0)
    (SepWP.mono hf (fun _ _ _ _ hp => hp) ?_) ?_)
  · rw [hsplit, hframe, ← nestedByte_env_prefix J γ _ tp brkStart b ivs s0 sm
      hprocm hvm.2.2.1]
    dsimp only [MallocngInitBlock]
    sep_entail
  · intro sf Q hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨nestedOuterGrowthOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps ho.1, ho.2⟩
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hlrf, hprocf, data,
      hne, halign, hwrap, hkept, haccount, hQ⟩
    apply SepWP.done hpcf hrunf
    intro hclf
    have hspaf : sf.spAligned = true := by simpa only [State.spAligned, hspf] using hspal
    have h19f : sf.readReg64 .x19 = vec := hcsf.1.trans h19m
    have h20f : sf.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 8) :=
      hcsf.2.1.trans h20m
    have hstablef := nestedByteGrowStable_trans hstablem
      (nestedByteGrowStable_of_calleeSaved hcsf hprocf)
    have hcell : s0.sp - 56#64 = sf.sp + 8#64 := by rw [hspf, hspm]; bv_arith
    apply MultiPlacedLib.sepWP_of_other_block (j := 41) (by decide) hclf
    have ht := nestedByte_grow_return_preserved s0 sf vec oldData data capacity
      (max (2 * capacity) 8) hpcf hrunf hspaf h19f h20f hstablef
    have ht' : SepWP _ _ _ _
        (sepPost (fun sg => ProofLib.NonSyscallPreserved sf sg ∧
          sg.sp = sf.sp + 64#64 ∧ CalleeSavedPreserved s0 sg ∧
          sg.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sg)
          ((vec ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 8)) ∗
            ((vec + 8#64) ↦₆₄ data) ∗ memRegion sf.sp 64)) :=
      SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht'
      (F := memRegion (sm.sp - 32#64) 32 ∗
        (MallocngInitBlock J γ).interp data
          (max (2 * capacity) 8, oldBs.take (max (2 * capacity) 8)) ∗
        MallocngPostEnv J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart (mallocngReallocBudget true (some (capacity, oldBs))
            (max (2 * capacity) 8) b) ivs sm sf ∗
        stackFrameAt (sm.sp - 32#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · apply Entails.trans (sepConj_mono_left hQ)
      rw [hcell, hspf, hspm]
      dsimp only [MallocngInitBlock]
      sep_entail
    · intro sg Pg hpcg hrung hg
      rcases hg with ⟨⟨hvmt, hspg, hcsg, hlrg, hprocg⟩, hQg⟩
      have htail : MallocngProcPreserved sf sg := by
        have hfproc : MallocngProcPreserved s0 sf := by
          rcases hstablef with ⟨_, _, _, _, _, _, _, _, _, hp⟩
          exact hp
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨?_, hcsg, hlrg, hprocg, data, hne, halign, hwrap, hkept, ?_, ?_⟩
      · rw [hspg, hspf, hspm]
        bv_arith
      · exact nestedByte_callAccounting_prefix hprocm hvm.2.1
          (nestedByte_callAccounting_resume haccount htail hvmt.2.1)
      · have he := nestedByte_postEnv_resume J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart (mallocngReallocBudget true (some (capacity, oldBs))
            (max (2 * capacity) 8) b) ivs sm sf sg htail hvmt.2.2.1 hvmt.2.1
        rw [nestedByte_postEnv_prefix J γ _ tp brkStart
          (mallocngReallocBudget true (some (capacity, oldBs)) (max (2 * capacity) 8) b)
          ivs s0 sm sg hvm.2.1] at he
        have he' := sepConj_mono_right
          (P := (vec ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 8)) ∗
            ((vec + 8#64) ↦₆₄ data) ∗ memRegion sf.sp 64)
          (sepConj_mono_right (P := memRegion (sm.sp - 32#64) 32)
            (sepConj_mono_right (P := (MallocngInitBlock J γ).interp data
              (max (2 * capacity) 8, oldBs.take (max (2 * capacity) 8)))
              (sepConj_mono_left
                (Q := stackFrameAt (sm.sp - 32#64) mallocngStackBytes) he)))
        apply Entails.trans hQg
        apply Entails.trans he'
        rw [hframe, hspf, hspm]
        dsimp only [MallocngInitBlock]
        sep_entail

end CaseStudies.AlloyRlp.Proofs
