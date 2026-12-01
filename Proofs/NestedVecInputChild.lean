module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputMalloc
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact terminal OOM at an actual reachable Tier C stock malloc entry.
This is internal execution evidence; it does not change any reviewed Spec. -/
def NestedInputMallocOom [RlpTierCHeapPlaced] (request peak : Nat) (s0 sf : State) : Prop :=
  ∃ sc : State,
    Steps (nestedPC9.rebase nestedPl9.base (fun _ => none)) s0 sc ∧
    sc.status = .Running ∧ sc.pc = nestedMpl.base 22 ∧
    (sc.readReg64 .x0).toNat = request ∧
    MallocngOomCond Syscall.standard request peak sc sf

theorem nestedInputMallocOom_prefix [RlpTierCHeapPlaced] {request peak : Nat}
    {s0 sm sf : State}
    (hs : Steps (nestedPC9.rebase nestedPl9.base (fun _ => none)) s0 sm)
    (ho : NestedInputMallocOom request peak sm sf) :
    NestedInputMallocOom request peak s0 sf := by
  rcases ho with ⟨sc, hc, hr, hp, hreq, ho⟩
  exact ⟨sc, hs.trans hc, hr, hp, hreq, ho⟩

/-- A complete nonempty borrowed child iteration: real descriptor loads and
size check, compiler marker, stock malloc, stock memcpy and Rust descriptor
stores. Its allocator outcome is derived from hAlloc, never assumed. -/
theorem nestedInput_child [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (values : List UInt8) (input borrowed record tp brkStart : BitVec 64)
    (remaining : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hb : values.length < 2^63)
    (hmax : values.length ≤ MallocngMaxAllocSize)
    (hpos : 0 < remaining) (hrem : remaining < 2^64)
    (hpc : s0.pc = nestedPl9.base + 136#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 remaining)
    (hx27 : s0.readReg64 .x27 = record + 16#64)
    (hx28 : s0.readReg64 .x28 = borrowed + 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let source := pointsTo64RO borrowed input ∗
      pointsTo64RO (borrowed + 8#64) (BitVec.ofNat 64 values.length)
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none))
      (nestedPl9.base + (if remaining = 1 then 232#64 else 136#64)) s0
      (source ∗ inputBytes input values ∗ memRegion record 24 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x26 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x27 = record + 40#64 ∧ sf.readReg64 .x28 = borrowed + 24#64 ∧
        nestedInputLoopStable s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + values.length < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound values.length b.peakCount) s0 sf ∧
          (Q ⊢ source ∗ J.Block γ data values.length ∗ pointsToBytes data (values.map UInt8.toBitVec) ∗
            inputBytes input values ∗ (record ↦₆₄ BitVec.ofNat 64 values.length) ∗
            ((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true values.length b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜NestedInputMallocOom values.length b.peakCount s0 sf⌝) := by
  dsimp only
  have hlen := List.length_pos_iff.mpr hne
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC9.rebase nestedPl9.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedInput_child_enter s0 borrowed input values.length hlen hb hpc hrun hsp hx28 hcl)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC9.rebase nestedPl9.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x0 = BitVec.ofNat 64 values.length ∧
        sm.readReg64 .lr = nestedPl9.base + 164#64 ∧
        sm.readReg64 .x23 = BitVec.ofNat 64 values.length ∧ sm.readReg64 .x25 = input ∧
        sm.readReg64 .x26 = s0.readReg64 .x26 ∧
        sm.readReg64 .x27 = s0.readReg64 .x27 ∧ sm.readReg64 .x28 = borrowed + 8#64 ∧
        nestedInputLoopStable s0 sm)
        (pointsTo64RO borrowed input ∗ pointsTo64RO (borrowed + 8#64) (BitVec.ofNat 64 values.length)))
      (fun sf => ⌜NestedInputMallocOom values.length b.peakCount s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref) (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  refine SepWP.bind_sepPost hpref'
    (F := inputBytes input values ∗ memRegion record 24 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, h0m, hlrm, h23m, h25m, h26m, h27m, h28m, hstablem⟩
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2
  apply SepWP.done hpcm hrunm
  intro hclm
  have htail := nestedInput_child_malloc_store hAlloc γ sm values input record (borrowed + 8#64)
    tp brkStart remaining b ivs (by omega) hmax hpos hrem hpcm hrunm
    (by simpa only [State.spAligned, hstablem.1] using hsp)
    h0m h23m h25m (h26m.trans hx26) (h27m.trans hx27) h28m hlrm hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame htail
    (F := pointsTo64RO borrowed input ∗
      pointsTo64RO (borrowed + 8#64) (BitVec.ofNat 64 values.length)))) ?_ ?_
  · rw [hstablem.1, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨Q', ⟨h26f, h27f, h28f, hstablef, data, hdata, halign, hwrap, haccount, hQ'⟩, hQ⟩
    have hstable : nestedInputLoopStable s0 sf := by
      unfold nestedInputLoopStable MallocngProcPreserved at *
      simp_all
    refine ⟨h26f, h27f, by rw [h28f]; bv_arith, hstable, data, hdata, halign, hwrap,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, ?_⟩
    rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngAllocBudget true values.length b) ivs s0 sm sf hvm.2.1, hstablem.1] at hQ'
    apply Entails.trans hQ
    apply Entails.trans (sepConj_mono_left hQ')
    sep_entail
  · intro sf R hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    refine ⟨⟨sm, hsteps, hrunm, hpcm, ?_, ho.1⟩, ho.2⟩
    rw [h0m, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end CaseStudies.AlloyRlp.Proofs
