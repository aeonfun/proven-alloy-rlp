module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSlotRequest
public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

gen_block_fetches raw 26 alloyRlpTierCHeapMultiLib RlpRawPlaced 590 rebase rho sub [0 → 2356]

gen_placed_odd_sites rawPC26 rawLib26 rawTree26 raw26_code_eq raw26_tree_size
  via_placement rawPl26 rawPlaceable26 [20 → 20]

@[simp, arm64_norm] theorem raw_slot_add_24_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 24#64) =
      some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 24, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002c3#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm, wp_norm] theorem raw_slot_context_addr [RlpRawPlaced] :
    rawPl26.ρ "__malloc_context" = (rawAllocatorAddrs rawMpl).ctx := raw_malloc_context_addr

/-- Pure allocator instruction segments retain the actual physical budget
in addition to process, break and SIMD preservation. -/
def RawSlotPureStatePres (s0 sf : State) : Prop :=
  PureStatePres s0 sf ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.mem.perm = s0.mem.perm

theorem RawSlotPureStatePres.trans {s0 s1 s2 : State}
    (h01 : RawSlotPureStatePres s0 s1) (h12 : RawSlotPureStatePres s1 s2) :
    RawSlotPureStatePres s0 s2 := ⟨h01.1.trans h12.1, h12.2.1.trans h01.2.1, h12.2.2.trans h01.2.2⟩

/-! Actual alloc_slot prologue, active-head load and first two dispatch
branches. The entire original core, exact saves and arbitrary caller frame
are retained; physical preservation is proved from real instructions. -/

theorem raw_slot_entry_to_030 [RlpRawPlaced]
    {inflight sc req : Nat} (hsc : sc < 48) {γ : GhostName}
    {u29 u30 u21 u22 u23 u24 u25 u26 brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt}
    (s0 : State) (Frame : SepProp)
    (hpc : s0.pc = rawPl26.base) (hrun : s0.status = .Running) (hsAl : s0.spAligned = true)
    (hw0_sc : (s0.readReg32 .x0).toNat = sc) (hx1_req : (s0.readReg64 .x1).toNat = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_030) s0
      (SlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
       MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s0.brk liveCost peakCost st ∗ Frame)
      (fun sf P_f =>
        ∃ h1 : sc < st.ctx.active.length,
          sf.status = .Running ∧ sf.sp = s0.sp - 96#64 ∧ sf.spAligned = true ∧
          RawSlotPureStatePres s0 sf ∧
          sf.readReg64 .x1 = BitVec.ofNat 64 sc + 10#64 ∧
          sf.readReg64 .x2 = st.ctx.active[sc]'h1 ∧
          sf.readReg64 .x3 = (rawAllocatorAddrs rawMpl).ctx ∧
          sf.readReg64 .x21 = BitVec.ofNat 64 sc ∧
          sf.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx ∧
          sf.readReg64 .x23 = BitVec.ofNat 64 sc ∧
          sf.readReg64 .x25 = BitVec.ofNat 64 req ∧
          sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
          sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
          sf.readReg64 .x30 = s0.readReg64 .x30 ∧
          P_f = (SlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .x30)
            (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
            (s0.readReg64 .x25) (s0.readReg64 .x26) ∗
            MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hf24 := raw_slot_add_24_fetch rawPl26.base (fun _ => none)
  conv => arg 4; rw [← sepConj_assoc, sepConj_comm (SlotSaved8 _ _ _ _ _ _ _ _ _), sepConj_assoc]
  apply sepWP_coreSt_wf; intro hwf
  have h1 : sc < st.ctx.active.length := by rw [hwf.ctx_lens.1]; exact hsc
  obtain ⟨RestAct, hCtxFoc, _⟩ := ctx_focus_active (rawAllocatorAddrs rawMpl).ctx st.ctx hwf.ctx_lens.1 hsc (st.ctx.active[sc]'h1)
  have hActAddr := active_slot_addr_eq (rawAllocatorAddrs rawMpl).ctx hsc
  have hSxtw := sbfm_sxtw_sc_of_lt48 (v := s0.readReg64 (Reg.gpr 0#5)) hsc hw0_sc
  have hLoadAddr :
      (rawAllocatorAddrs rawMpl).ctx + (((s0.readReg64 (Reg.gpr 0#5) >>> 0 &&& 0xffffffff#64 |||
        (if (s0.readReg64 (Reg.gpr 0#5)).getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
          0xffffffff00000000#64) + 10#64) <<< 3) =
      (rawAllocatorAddrs rawMpl).ctx + 80#64 + BitVec.ofNat 64 (8 * sc) := by
    rw [hSxtw]; exact hActAddr
  have hx1Bv : s0.readReg64 .x1 = BitVec.ofNat 64 req := by
    apply BitVec.eq_of_toNat_eq
    rw [hx1_req, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hx1_req ▸ (s0.readReg64 .x1).isLt)]
  conv => arg 4; rw [coreSt_eq_parts hwf, hCtxFoc]; simp only [SlotSaved8, sepConj_assoc]
  dsimp only [allocSlotOff_030]
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  wp_step
  wp_stp64_cl m3 hm3 hcl2 hcl3
  iterate 2 wp_step
  wp_stp64_cl m4 hm4 hcl3 hcl4
  wp_steps
  have hperm := hm4.trans (hm3.trans (hm2.trans hm1))
  refine SepWP.done (by simp) (by simp [hrun])
    ⟨h1, by simp [hrun], by simp, by simpa [State.spAligned] using hsAl, (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]),
     by simp, by simp, by simp, by simp, by simp, by simp,
     by simp,
     by simp, by simp, by simp, by simp, by simp, ?_⟩
  simp only [State.setPC, State.setMem, State.writeReg64]
  conv => rhs; rw [← sepConj_assoc, sepConj_comm (SlotSaved8 _ _ _ _ _ _ _ _ _), sepConj_assoc, coreSt_eq_parts hwf, hCtxFoc]; simp only [SlotSaved8, sepConj_assoc]

theorem raw_slot_030_zero_to_ag [RlpRawPlaced]
    {sp0 u19 u20 u27 u28 : BitVec 64}
    (s : State) (Frame : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_030) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hsAl : s.spAligned = true)
    (hx2 : s.readReg64 .x2 = 0#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_ag) s
      (SlotSaved4 sp0 u19 u20 u27 u28 ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = sp0 - 96#64 ∧ sf.spAligned = true ∧
        RawSlotPureStatePres s sf ∧
        (∀ r, sf.readReg64 r = s.readReg64 r) ∧
        P_f = (SlotSaved4 sp0 (s.readReg64 .x19) (s.readReg64 .x20)
          (s.readReg64 .x27) (s.readReg64 .x28) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  conv => arg 4; simp only [SlotSaved4, sepConj_assoc]
  dsimp only [allocSlotOff_030, allocSlotOff_ag] at hpc ⊢
  wp_step
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_stp64_cl m2 hm2 hcl1 hcl2
  have hperm := hm2.trans hm1
  refine SepWP.done (by simp) (by simp [hrun])
    ⟨by simp [hrun], by simpa using hsp, by simpa [State.spAligned] using hsAl, (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]),
     fun r => by simp, ?_⟩
  conv => rhs; simp only [SlotSaved4, sepConj_assoc]

theorem raw_slot_030_fast_to_208 [RlpRawPlaced]
    {inflight : Nat} {γ : GhostName} {brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hAvNe : g.availMask ≠ 0#32)
    (s : State) (Frame : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_030) (hrun : s.status = .Running)
    (hx2 : s.readReg64 .x2 = g.metaPtr) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_fast_pop) s
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧ sf.mem = s.mem ∧
        sf.readReg32 .x0 = g.availMask ∧ sf.readReg64 .x2 = g.metaPtr ∧
        (∀ r, r ≠ .x0 → sf.readReg64 r = s.readReg64 r) ∧
        P_f = (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st ∗ Frame))
      (fun _ => ⌜False⌝) := by
  apply sepWP_coreSt_wf; intro hwf
  have hMetaNe0 : g.metaPtr ≠ 0#64 := by
    intro h0; have hLo := (meta_ownedRw_of_mem_groups hwf hg).1; rw [h0] at hLo; simp at hLo
  obtain ⟨RestMeta, hBmMeta⟩ := byteMap_focus_meta hwf hg
  conv => arg 4; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]
  dsimp only [allocSlotOff_030, allocSlotOff_fast_pop] at hpc ⊢
  wp_steps
  refine SepWP.done (by simp) (by simp [hrun])
    ⟨by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), rfl,
     by simp [State.readReg32], by simpa using hx2,
     fun r r0 => by simp only [State.readReg64_setPC, State.readReg64_writeReg64_ne, ne_eq, r0, not_false_eq_true], ?_⟩
  simp only [State.setPC, State.writeReg64]
  conv => rhs; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]


end CaseStudies.AlloyRlp.Proofs.Raw
