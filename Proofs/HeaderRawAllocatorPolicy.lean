module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMprotect
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow
public import VerifiedLibraries.Mallocng.Proofs.Common

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches raw 25 alloyRlpTierCHeapMultiLib RlpRawPlaced 190 rebase rho sub
  [0 → 216, 220 → 328, 332 → 420, 424 → 472, 476 → 524,
    548 → 564, 596 → 756]

@[simp, arm64_norm, wp_norm] theorem raw_meta_mprotect_target [RlpRawPlaced] :
    rawPl25.base + 560#64 + (rawPl25.ρ "mprotect" - rawPl25.base - 560#64) =
      rawPl35.base := by
  have hl : lookupBlockSym "mprotect" alloyRlpTierCHeapMultiLib.blocks = some (35, 0) := by decide
  have ha : rawPl25.ρ "mprotect" = rawPl35.base := by
    simp [rawPl25, rawPl35, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The real metadata-page activation request writes W2=3 before the BL.
The incoming upper X2 bits and all incoming X0/X1 bits are unrestricted. -/
theorem raw_meta_mprotect_request [RlpRawPlaced] (s0 : State)
    (addr len : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 548#64) (hrun : s0.status = .Running)
    (ha : s0.readReg64 .x21 = addr) (hl : s0.readReg64 .x24 = len) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) rawPl35.base s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = addr ∧ sf.readReg64 .x1 = len ∧
        sf.readReg64 .x2 = 3#64 ∧ sf.readReg64 .lr = rawPl25.base + 564#64 ∧
        sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
        MallocngProcPreserved s0 sf ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = addr ∧ sf.readReg64 .x24 = len ∧
        sf.brk = s0.brk) emp) := by
  unfold MallocngProcPreserved
  wp_steps
  wp_done

/-- Compose the actual activation call site with the actual musl wrapper
prefix, deriving RW-mprotect syscall policy from instructions rather than
an incoming X2 premise. The SVC itself has not executed at this cut. -/
theorem raw_meta_mprotect_toSvc [RlpRawPlaced] (s0 : State)
    (addr : BitVec 64) (len : Nat)
    (hpc : s0.pc = rawPl25.base + 548#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (ha : s0.readReg64 .x21 = addr) (hl : s0.readReg64 .x24 = BitVec.ofNat 64 len)
    (hl_al : 4096 ∣ len) (ha_al : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + len ≤ 2^48)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl35.base + 56#64) s0
      (stackFrame s0 16 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (sepPost (fun sf => HeapAllocSvcState sf ∧ sf.readReg64 .x0 = addr ∧
        (sf.readReg64 .x1).toNat = len ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.sp = s0.sp - 16#64)
        (((s0.sp - 16#64) ↦₆₄ s0.readReg64 .fp) ∗
          ((s0.sp - 8#64) ↦₆₄ (rawPl25.base + 564#64)) ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) := by
  have hlen : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hreq := raw_meta_mprotect_request s0 addr (BitVec.ofNat 64 len) hpc hrun ha hl
  rw [← emp_sepConj (stackFrame s0 16 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))]
  refine heapVecU8_seq_frame hreq ?_
  intro sm Q hpcm hrunm ⟨⟨hx0, hx1, hx2, hlr, hfp, hspm, hmem, hphys, _⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [emp_sepConj]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hx2w : sm.readReg32 .x2 = 3#32 := by simp only [State.readReg32, hx2]; rfl
  have hc : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have hwp := rawAllocator_mprotect_toSvc sm addr len hpcm hrunm hspA hx0
    (by rw [hx1, hlen]) hx2w hl_al ha_al hfit
  have hcross := SepWP.of_sameHooks
    (P := rawPC25.rebase rawPl25.base (fun _ => none))
    (Q := rawPC35.rebase rawPl35.base (fun _ => none))
    (by intro pc
        exact (PlacedLib.externAt?_program_rebase_none rawLib35 rawPl35 rawPl35.base pc).trans
          (PlacedLib.externAt?_program_rebase_none rawLib25 rawPl25 rawPl25.base pc).symm)
    rfl (hc 35 (by decide)) hwp
  simpa only [stackFrame, hspm, hfp, hlr, hphys] using hcross

theorem raw_brk_svc_policy (s : State) (hx8 : s.readReg64 .x8 = SYS_BRK) :
    HeapAllocSvcState s := by
  simp [HeapAllocSvcState, hx8, SYS_BRK, SYS_MPROTECT]

/-- The real brk-growth prefix sets SYS_BRK before reaching its SVC. -/
theorem raw_meta_brk_grow_request [RlpRawPlaced] (s0 : State) (newBrk : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 284#64) (hrun : s0.status = .Running)
    (hx22 : s0.readReg64 .x22 = newBrk) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 292#64) s0 emp
      (sepPost (fun sf => HeapAllocSvcState sf ∧ sf.readReg64 .x0 = newBrk ∧
        sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.sp = s0.sp) emp) := by
  refine SepWP.mono (post := sepPost (fun sf => sf.readReg64 .x8 = SYS_BRK ∧
    sf.readReg64 .x0 = newBrk ∧ sf.mem = s0.mem ∧
    sf.physMemAvail = s0.physMemAvail ∧ sf.sp = s0.sp) emp) ?_ ?_
  · unfold SYS_BRK
    wp_steps
    wp_done
  · rintro sf Q _ _ ⟨⟨hx8, hregs⟩, hQ⟩
    exact ⟨⟨raw_brk_svc_policy sf hx8, hregs⟩, hQ⟩

/-- The initial brk query likewise reaches an actual permitted SVC, with
zero argument and without changing memory or the physical budget. -/
theorem raw_meta_brk_query_request [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base + 424#64) (hrun : s0.status = .Running) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 432#64) s0 emp
      (sepPost (fun sf => HeapAllocSvcState sf ∧ sf.readReg64 .x0 = 0#64 ∧
        sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.sp = s0.sp) emp) := by
  refine SepWP.mono (post := sepPost (fun sf => sf.readReg64 .x8 = SYS_BRK ∧
    sf.readReg64 .x0 = 0#64 ∧ sf.mem = s0.mem ∧
    sf.physMemAvail = s0.physMemAvail ∧ sf.sp = s0.sp) emp) ?_ ?_
  · unfold SYS_BRK
    wp_steps
    wp_done
  · rintro sf Q _ _ ⟨⟨hx8, hregs⟩, hQ⟩
    exact ⟨⟨raw_brk_svc_policy sf hx8, hregs⟩, hQ⟩

/-- The metadata reserve page promoted by mprotect already belongs to the
current exact allocator dynamic intervals, by the reviewed count invariant. -/
theorem raw_meta_activation_range (st : MallocngSt) (budget : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (ap : BitVec 64)
    (hc : MallocngCountIvsWF budget ivs st) (ha : ap ∈ st.availMetaPages) :
    ∀ a, InRegion ap 4096 a → MallocngInIntervals ivs a := by
  intro a hin
  refine ⟨(ap, 4096), ?_, hin⟩
  rw [hc.2.2.1]
  unfold dynamicRootRegions
  simp only [List.mem_append]
  exact Or.inl (Or.inr (List.mem_map.mpr ⟨ap, ha, rfl⟩))

end CaseStudies.AlloyRlp.Proofs.Raw
