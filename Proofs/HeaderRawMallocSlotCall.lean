module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotInvoke

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Exact real call history retained by small malloc. The recursive result
is anchored at the actual BL destination, not an assumed allocator return. -/
structure RawMallocSlotCallHistory [RlpRawPlaced]
    (entry call sf : State) (req : BitVec 64) (sc peakCount : Nat) : Prop where
  dispatch : RawMallocSmallDispatch entry call req sc
  callAligned : call.spAligned = true
  callReturn : call.readReg64 .lr = rawPl27.base + 768#64
  stable : RawSlotRecursiveStable sc peakCount call sf

def rawMallocSlotCallStorage [RlpRawPlaced] (entry sf : State) (st : MallocngSt)
    (bud : MallocngBudget) (γ : GhostName) (tp req : BitVec 64) (sc : Nat) : SepProp :=
  ∃∗ call : State,
    ⌜RawMallocSlotCallHistory entry call sf req sc bud.peakCount ∧
      MallocngWFInflight 0 (rawAllocatorAddrs rawMpl).base entry.brkStart entry.brk bud.liveCost bud.peakCost st⌝ ∗
    rawSlotRecursivePost sc req.toNat 0 γ tp entry.brkStart bud.liveCost bud.peakCost bud.peakCount st call sf ∗
    MallocImplSavedRegs entry (entry.sp - 80#64) ∗
    stackFrameAt (entry.sp - 80#64 - BitVec.ofNat 64 ((allocSlotDepthBound sc + 1) * 96 + 224))
      (624 - ((allocSlotDepthBound sc + 1) * 96 + 224))

/-- Actual small malloc request +756, real BL into block26, complete
recursive execution and real return to +768. No allocator-contract,
recursive correctness, allocation-success or local callee premise remains. -/
theorem raw_malloc_slot_call [RlpRawPlaced]
    (entry s : State) (st : MallocngSt) (bud : MallocngBudget) (γ : GhostName) (tp req : BitVec 64)
    (sc : Nat) (ivs : List (BitVec 64 × Nat))
    (hc : MallocngCountIvsWF bud ivs st) (hd : RawMallocSmallDispatch entry s req sc)
    (hal : entry.spAligned = true) (htp : entry.tpidrEl0 = tp)
    (hpc : s.pc = rawPl27.base + 756#64) (hrun : s.status = .Running) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 768#64) s
      (rawMallocSmallStorage entry st bud γ tp)
      (sepPostState (fun sf => sf.sp = entry.sp - 80#64 ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => rawMallocSlotCallStorage entry sf st bud γ tp req sc))
      (fun sf => ⌜∃ call : State, RawMallocSmallDispatch entry call req sc ∧
        RawSlotRecursiveOom st call sf sc bud.peakCount⌝) := by
  let Core := MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
    entry.brkStart entry.brk bud.liveCost bud.peakCost st
  let Rest := MallocImplSavedRegs entry (entry.sp - 80#64) ∗ stackFrameAt (entry.sp - 80#64) 624 ∗
    MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp
  have he : rawMallocSmallStorage entry st bud γ tp = Core ∗ Rest := by
    dsimp only [rawMallocSmallStorage, Core, Rest]; ac_rfl
  rw [he]
  apply SepWP.weaken_pre (raw_malloc_core_remember_wf 0 γ (rawAllocatorAddrs rawMpl)
    entry.brkStart entry.brk bud.liveCost bud.peakCost st Rest)
  apply SepWP.pure_elim
  intro hwf
  apply SepWP.weaken_pre (Entails.of_eq he.symm)
  have hr := SepWP.mono (raw_malloc_slot_request entry s req sc hd hpc hrun)
    (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜∃ call : State, RawMallocSmallDispatch entry call req sc ∧
      RawSlotRecursiveOom st call sf sc bud.peakCount⌝) (by intro sf R _ ho; simp at ho)
  refine SepWP.weaken_pre (by simp only [emp_sepConj]; exact Entails.refl _)
    (heapVecU8_seq_frame hr (F := rawMallocSmallStorage entry st bud γ tp) ?_)
  rintro call Q hpcC hrunC ⟨⟨hdC, hw0C, hx1C, hlrC, hmemC, hcsC⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [emp_sepConj]
  obtain ⟨hi, hStk, hCount, hw0, hFit⟩ := raw_malloc_slot_bounds hdC hc
  let subFr := (allocSlotDepthBound sc + 1) * 96 + 224
  let Tail := stackFrameAt (entry.sp - 80#64 - BitVec.ofNat 64 subFr) (624 - subFr)
  let Frame := MallocImplSavedRegs entry (entry.sp - 80#64) ∗ Tail
  have hStack : stackFrameAt (entry.sp - 80#64) 624 = stackFrame call subFr ∗ Tail := by
    rw [stackFrameAt_split_top (entry.sp - 80#64) subFr 624 hStk (by decide),
      solver_stackFrameAt_eq_memRegion (entry.sp - 80#64) subFr (by omega)]
    dsimp only [stackFrame, Tail]
    rw [hdC.sp]
  have hAlC : call.spAligned = true := by
    simpa only [State.spAligned, hdC.sp] using spAligned_sub entry.sp 80#64 hal
  have hCall := raw_slot_recursive_call sc req.toNat 0 γ tp bud.liveCost bud.peakCost bud.peakCount st
    hdC.classBound hFit hi hCount (rawPC27.rebase rawPl27.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    call hpcC hrunC hAlC (hdC.process.2.2.1.trans htp)
    (hw0C ▸ hw0) (by rw [hx1C]) hdC.loaded
  rw [hlrC] at hCall
  have hCall' := SepWP.mono hCall (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜∃ call : State, RawMallocSmallDispatch entry call req sc ∧
      RawSlotRecursiveOom st call sf sc bud.peakCount⌝) (by
      intro sf R _ ho
      rw [satisfies_pure_sepConj] at ho ⊢
      exact ⟨⟨call, hdC, ho.1⟩, ho.2⟩)
  refine SepWP.weaken_pre ?_ (SepWP.mono (raw_slot_frame_state (F := Frame) hCall') ?_)
  · apply Entails.of_eq
    dsimp only [rawMallocSmallStorage, Frame]
    rw [hStack, hdC.process.2.2.2.1, hdC.brk]
    dsimp only [subFr]
    simp only [Nat.mul_comm, Nat.add_comm]
    ac_rfl
  rintro sf Qf _ _ ⟨hf, hQf⟩
  refine ⟨⟨hf.1.trans hdC.sp, hf.2.2.1⟩, Entails.trans hQf ?_⟩
  unfold rawMallocSlotCallStorage
  apply Entails.sepExists_right call
  apply Entails.pure_right ⟨⟨hdC, hAlC, hlrC, hf⟩, hwf⟩
  dsimp only [Frame, Tail]
  rw [hdC.process.2.2.2.1]
  exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
