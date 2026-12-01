module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLazyReturn
public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocatorCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual metadata relocation resolves to the original allocator
context address. The nominal heap base does not enter this equality. -/
theorem raw_meta_context_addr [RlpRawPlaced] :
    rawPl25.ρ "__malloc_context" = (rawAllocatorAddrs rawMpl).ctx := by
  rw [raw_allocator_addrs]
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [rawPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl,
    heapMallocngAddrs, mallocngAddrsOfPlacement]

theorem raw_meta_libc_addr [RlpRawPlaced] :
    rawPl25.ρ "__libc" = (rawAllocatorAddrs rawMpl).libc := by
  rw [raw_meta_libc_resolve, raw_allocator_addrs]
  rfl

/-- Every original core resource outside the context and auxiliary table.
The complete original ByteMap, PROT_NONE map and mapping tokens are retained
until the freshly allocated metadata storage is resealed. -/
def rawMetaCoreRest (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (st : MallocngSt) : SepProp :=
  MallocngLiveAuth γ st.liveMap ∗ (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗
    (A.aaReplaced ↦₃₂ 0#32) ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st)

/-- Complete first metadata allocation from the original concrete core and
runtime. Context byte layout, auxiliary ownership and TLS errno are derived
from those original resources, rather than assumed as local entry cells.
The post retains all old spatial resources alongside exact new-page storage;
it deliberately does not claim a new global invariant before resealing it. -/
theorem raw_meta_lazy_core_return [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (hzero : st.ctx.initDone = 0#32)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime A tp ∗ stackFrame s0 224)
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        RawMetaInitialMapping s0 sf 8192)
        (fun sf => ∃∗ errnoVal : BitVec 32,
          rawLazyInitialStorage s0 st γ tp errnoVal sf ∗ rawMetaCoreRest γ A st ∗
          ((A.libc + 3#64) ↦₈ 0#8) ∗ memRegion (s0.sp - 224#64) 80))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 8192 ∨ ¬ MallocngHasGap sf.mem 8192) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  unfold MallocngCoreStInflightA
  rw [sepConj_assoc]
  apply SepWP.pure_elim
  intro hwf
  unfold MallocngRuntime
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro errnoVal
  obtain ⟨hact, huse, hunmap, hbounce, hpad, _⟩ := hwf.ctx_lens
  have hcells := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx st.ctx
    hact huse hunmap hbounce (by rw [hpad]; rfl)
  rw [hcells]
  have hs : stackFrame s0 224 =
      memRegion (s0.sp - 224#64) 80 ∗ stackFrame s0 144 :=
    memRegion_split_sub s0.sp 224 80 144
  rw [hs]
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (SepWP.mono (raw_meta_lazy_initial_return s0 st hwf hzero γ tp errnoVal hpc hrun hsp htp hcl)
      (fun _ _ _ _ hp => hp))
    (F := rawMetaCoreRest γ (rawAllocatorAddrs rawMpl) st ∗
      (((rawAllocatorAddrs rawMpl).libc + 3#64) ↦₈ 0#8) ∗ memRegion (s0.sp - 224#64) 80)
    ?_)
  · simp only [raw_meta_context_addr, raw_meta_libc_addr, rawMetaCoreRest]
    sep_entail
  · intro sf Q hpcf hrunf ⟨hp, hQ⟩
    apply SepWP.done hpcf hrunf
    refine ⟨hp, ?_⟩
    apply Entails.trans (sepConj_mono_left hQ)
    apply Entails.sepExists_right errnoVal
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
