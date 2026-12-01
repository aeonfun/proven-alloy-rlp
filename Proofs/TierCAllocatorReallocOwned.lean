module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocEntry
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocInPlace

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Recover the real live slot, concrete heap and arbitrary initialized suffix
from owned tight realloc resources. All model facts are derived by the ghost
authority/token agreement; no independent model premise is introduced. -/
theorem realloc_unpack (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (tp brkStart : BitVec 64) (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (s : State) (p : BitVec 64) (oldSz : Nat) (origBs : List (BitVec 8))
    (hWf : (MallocngTightInitBlock γ 16).pureWf p (oldSz, origBs)) :
    MallocngEnv mallocngIface γ A tp brkStart bgt ivs s ∗
      (MallocngTightInitBlock γ 16).interp p (oldSz, origBs) ⊢
    ⌜s.tpidrEl0 = tp ∧ s.brkStart = brkStart⌝ ∗
      ∃∗ st : MallocngSt, ∃∗ g : GroupDesc, ∃∗ idx : Nat, ∃∗ oldEff : Nat,
      ∃∗ tailBs : List (BitVec 8),
        ⌜g ∈ st.groups ∧
          (∃ hIdx : idx < g.slots.length, g.slots[idx]'hIdx = .liveUser p oldSz oldEff) ∧
          LiveUserBlockFacts st g idx p oldSz oldEff ∧ st.liveMap.ov p = 0 ∧
          tailBs.length = oldSz - origBs.length⌝ ∗
        reallocReadPre A st (MallocngReadRest γ A tp brkStart s.brk bgt ivs st ∗
          MallocngTightBlock γ p oldSz 16 ∗ (p ↦ₛ (origBs ++ tailBs))) := by
  have hLen := hWf.2.2.2
  have hSize := hWf.2.2.1
  dsimp only [MallocngEnv, MallocngTightInitBlock]
  refine Entails.trans (Q :=
      ⌜s.tpidrEl0 = tp ∧ s.brkStart = brkStart⌝ ∗
      (mallocngIface.MallocngHeap γ A tp brkStart s.brk bgt ivs ∗ MallocngTightBlock γ p oldSz 16) ∗
      (p ↦ₛ origBs) ∗ memRegion (p + BitVec.ofNat 64 origBs.length) (oldSz - origBs.length))
    (by sep_entail) ?_
  apply sepConj_mono_right
  apply Entails.trans (sepConj_mono
    (mallocngHeap_read_liveUser_unpackTight γ A tp brkStart s.brk bgt ivs p oldSz 16)
    (sepConj_mono_right (memRegion_entails_exists_pointsToBytes (oldSz - origBs.length)
      (p + BitVec.ofNat 64 origBs.length) (by omega))))
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_elim; intro tailBs
  apply Entails.sepExists_elim; intro st
  apply Entails.sepExists_elim; intro g
  apply Entails.sepExists_elim; intro idx
  apply Entails.sepExists_elim; intro oldEff
  simp only [sepConj_assoc]
  apply Entails.pure_left
  rintro ⟨hg, hs, hF, hov⟩
  apply Entails.trans (Q := ⌜tailBs.length = oldSz - origBs.length⌝ ∗
    MallocngRoTablesAt A ∗ (A.ctx ↦ₛ st.ctx.toBytes) ∗
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    MallocngReadRest γ A tp brkStart s.brk bgt ivs st ∗
    MallocngTightBlock γ p oldSz 16 ∗
    (p ↦ₛ origBs) ∗ ((p + BitVec.ofNat 64 origBs.length) ↦ₛ tailBs)) (by sep_entail)
  apply Entails.pure_left
  intro hTail
  apply Entails.sepExists_right st
  apply Entails.sepExists_right g
  apply Entails.sepExists_right idx
  apply Entails.sepExists_right oldEff
  apply Entails.sepExists_right tailBs
  apply Entails.pure_right ⟨hg, hs, hF, by omega, hTail⟩
  rw [← pointsToBytes_append p origBs tailBs]
  unfold reallocReadPre
  sep_entail

/-- Exact register facts produced by the original metadata, stride, nominal
size and canary reads, for every live allocation representation. -/
def ReallocReadRegs (g : GroupDesc) (idx : Nat) (p : BitVec 64) (oldSz : Nat)
    (newSize : BitVec 64) (sf : State) : Prop :=
  sf.readReg64 .x0 = g.mem ∧ sf.readReg64 .x1 = g.packedWord ∧
  sf.readReg64 .x3 = BitVec.ofNat 64 ((g.slotEnd idx).toNat - p.toNat) ∧
  sf.readReg64 .x4 = (BitVec.ofNat 32 idx).zeroExtend 64 ∧
  sf.readReg64 .x5 = g.slotEnd idx ∧ sf.readReg64 .x6 = BitVec.ofNat 64 g.sc ∧
  sf.readReg64 .x7 = (g.packedWord.extractLsb' 0 16).zeroExtend 64 ∧
  sf.readReg64 .x19 = p ∧ sf.readReg64 .x20 = g.slotStart idx ∧
  sf.readReg64 .x21 = newSize ∧ sf.readReg64 .x22 = g.metaPtr ∧
  sf.readReg64 .x23 = p + BitVec.ofNat 64 oldSz ∧ sf.readReg64 .x24 = 0#64

/-- Execute every original read/check from the owned realloc environment.
No live-slot, model, canary, overhead or allocator-success premise is assumed.
The initialized bytes and tight token survive unchanged in the result. -/
theorem realloc_owned_read [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bgt : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State) (p newSize : BitVec 64)
    (oldSz : Nat) (origBs : List (BitVec 8)) (hWf : (MallocngTightInitBlock γ 16).pureWf p (oldSz, origBs))
    (hpc : s0.pc = tierCReallocPl31.base + 0x3c#64) (hrun : s0.status = .Running)
    (h19 : s0.readReg64 .x19 = p) (h21 : s0.readReg64 .x21 = newSize) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + 0x1b8#64) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗
        (MallocngTightInitBlock γ 16).interp p (oldSz, origBs))
      (fun sf Q => ReallocReadPres s0 sf ∧
        s0.tpidrEl0 = tp ∧ s0.brkStart = brkStart ∧
        ∃ st : MallocngSt, ∃ g : GroupDesc, ∃ idx oldEff : Nat, ∃ tailBs : List (BitVec 8),
          g ∈ st.groups ∧
          (∃ hIdx : idx < g.slots.length, g.slots[idx]'hIdx = .liveUser p oldSz oldEff) ∧
          LiveUserBlockFacts st g idx p oldSz oldEff ∧ st.liveMap.ov p = 0 ∧
          tailBs.length = oldSz - origBs.length ∧ ReallocReadRegs g idx p oldSz newSize sf ∧
          (Q ⊢ reallocReadPre tierCEnframeStoreAddrs st
            (MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart s0.brk bgt ivs st ∗
              MallocngTightBlock γ p oldSz 16 ∗ (p ↦ₛ (origBs ++ tailBs))))) := by
  apply SepWP.weaken_pre (realloc_unpack γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 p oldSz origBs hWf)
  apply SepWP.pure_elim
  rintro ⟨htp, hbrks⟩
  apply SepWP.exists_elim; intro st
  apply SepWP.exists_elim; intro g
  apply SepWP.exists_elim; intro idx
  apply SepWP.exists_elim; intro oldEff
  apply SepWP.exists_elim; intro tailBs
  apply SepWP.pure_elim
  rintro ⟨hg, hs, hF, hov, hTail⟩
  refine SepWP.mono (realloc_stage1_read_ok rfl hF hpc hrun h19 h21) ?_
  rintro sf Q _ _ ⟨⟨hPres, hRegs⟩, hQ⟩
  exact ⟨hPres, htp, hbrks, st, g, idx, oldEff, tailBs, hg, hs, hF, hov, hTail, hRegs, hQ⟩

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
