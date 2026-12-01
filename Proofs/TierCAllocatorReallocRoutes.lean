module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocOopInitialized

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The actual class-comparison fallback into the proved out-of-place body.
The comparison is discharged from the concrete live/requested size classes. -/
theorem realloc_class_oop_enter [RlpTierCHeapPlaced]
    (s0 : State) (g : GroupDesc) (idx : Nat) (p : BitVec 64) (oldSz newSz : Nat)
    (hnew : newSz ≤ 131051) (hsc : g.sc < 48 ∨ g.sc = 63)
    (hskip : sizeToClassUnits ((newSz + 3) / 16) + 1 < g.sc)
    (hpc : s0.pc = tierCReallocPl31.base + 600#64) (hrun : s0.status = .Running)
    (hRegs : ReallocReadRegs g idx p oldSz (BitVec.ofNat 64 newSz) s0)
    (h2 : s0.readReg32 .x2 = BitVec.ofNat 32 (sizeToClassUnits ((newSz + 3) / 16) + 1)) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + 608#64) s0 emp
      (sepPost (fun sf => ReallocReadPres s0 sf ∧
        ReallocReadRegs g idx p oldSz (BitVec.ofNat 64 newSz) sf) emp) := by
  have hsc31 : g.sc < 2^31 := by rcases hsc with h | h <;> omega
  have hc := sizeToClassUnits_lt_48 (u := (newSz + 3) / 16) (by omega)
  have hCmp : (BitVec.ofNat 32 g.sc).sle
      (BitVec.ofNat 32 (sizeToClassUnits ((newSz + 3) / 16) + 1)) = false := by
    rw [bv32_sle_iff_of_lt31 hsc31 (by omega), decide_eq_false_iff_not]
    omega
  rcases hRegs with ⟨h0, h1, h3, h4, h5, h6, h7, h19, h20, h21, h22, h23, h24⟩
  have h6w : s0.readReg32 .x6 = BitVec.ofNat 32 g.sc := by
    simp only [State.readReg32, h6]; bv_omega
  simp only [State.readReg32, Reg.x2] at h2
  unfold ReallocReadPres ReallocReadRegs ReallocUntouchedCS MallocngProcPreserved
  wp_steps 2
  wp_done

/-- The original large-path dispatch falls back to malloc/copy/free for a
slab allocation or a small request. All model/heap resources are a frame. -/
theorem realloc_large_oop_enter [RlpTierCHeapPlaced]
    (s0 : State) (g : GroupDesc) (idx : Nat) (p : BitVec 64) (oldSz newSz : Nat)
    (hnew : newSz < 2^64) (hsc : g.sc < 48 ∨ g.sc = 63)
    (hskip : g.sc < 48 ∨ newSz ≤ 131051)
    (hpc : s0.pc = tierCReallocPl31.base + 804#64) (hrun : s0.status = .Running)
    (hRegs : ReallocReadRegs g idx p oldSz (BitVec.ofNat 64 newSz) s0)
    (h2 : s0.readReg64 .x2 = 131051#64) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + 608#64) s0 emp
      (sepPost (fun sf => ReallocReadPres s0 sf ∧
        ReallocReadRegs g idx p oldSz (BitVec.ofNat 64 newSz) sf) emp) := by
  rcases hRegs with ⟨h0, h1, h3, h4, h5, h6, h7, h19, h20, h21, h22, h23, h24⟩
  have hTr : (BitVec.ofNat 64 g.sc).truncate 32 = BitVec.ofNat 32 g.sc := by bv_omega
  have hScLt : g.sc < 2^32 := by rcases hsc with h | h <;> omega
  have hGuard : (if (47#32).ult (BitVec.ofNat 32 g.sc) then
        (BitVec.ofNat 64 newSz).ule 131051#64 else true) = true := by
    rcases hskip with h | h
    · have hh : (47#32).ult (BitVec.ofNat 32 g.sc) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hScLt, decide_eq_false_iff_not]
        omega
      simp only [hh, Bool.false_eq_true, ↓reduceIte]
    · split
      · simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnew, decide_eq_true_eq]
        exact h
      · rfl
  unfold ReallocReadPres ReallocReadRegs ReallocUntouchedCS MallocngProcPreserved
  wp_steps 3
  wp_if hls
  · wp_done
  · have hLS : ConditionHolds .LS ({} : PState) = true := by decide
    exact False.elim (hls (by simpa only [arm64_norm, h6, h21, h2, hTr, hLS] using hGuard))

/-- Reassemble the unchanged concrete heap read pieces before executing the
out-of-place allocator path. No independent heap/model evidence is required. -/
theorem realloc_read_repack_env [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bgt : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s : State) (st : MallocngSt) (Rest : SepProp)
    (htp : s.tpidrEl0 = tp) (hbrks : s.brkStart = brkStart) :
    reallocReadPre tierCEnframeStoreAddrs st
      (MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart s.brk bgt ivs st ∗ Rest) ⊢
    MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s ∗ Rest := by
  unfold reallocReadPre
  apply Entails.trans (Q :=
    (MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart s.brk bgt ivs st) ∗ Rest)
    (by sep_entail)
  apply sepConj_mono_left
  apply Entails.trans (mallocngHeap_read_liveUser_repack γ tierCEnframeStoreAddrs tp brkStart s.brk bgt ivs st)
  exact Entails.pure_right ⟨htp, hbrks⟩ (Entails.refl _)

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
