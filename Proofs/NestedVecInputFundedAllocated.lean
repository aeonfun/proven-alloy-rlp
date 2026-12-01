module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputFundedReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Real funded outer malloc and every child allocation/copy through helper return. -/
theorem nestedInput_funded_malloc_return [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit : State) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × BitVec 64))
    (out borrowed tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hreq : 24 * children.length ≤ tierCFundingMaxRequest n)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^63 ∧ child.1.length ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 (24 * children.length))
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 children.length)
    (hx20 : s0.readReg64 .x20 = out) (hx23 : s0.readReg64 .x23 = borrowed)
    (hlr : s0.readReg64 .lr = nestedPl9.base + 92#64)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : (nestedInputBudget (children.map Prod.fst)
      (mallocngAllocBudget true (24 * children.length) b)).peakCost ≤ tierCFundingPeakCost h n)
    (hcount : (nestedInputBudget (children.map Prod.fst)
      (mallocngAllocBudget true (24 * children.length) b)).peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let b' := nestedInputBudget (children.map Prod.fst)
      (mallocngAllocBudget true (24 * children.length) b)
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        nestedInputBorrowed borrowed children ∗ nestedInputSaved s0.sp entry ∗ memRegion out 24)
      (fun sf Q => sf.sp = s0.sp + 96#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ (data : BitVec 64) (copies : List (List UInt8 × BitVec 64)),
          data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * children.length < 2^64 ∧
          copies.map Prod.fst = children.map Prod.fst ∧
          (Q ⊢ nestedInputBorrowed borrowed children ∗ nestedInputCopied mallocngIface γ data copies ∗
            (out ↦₆₄ BitVec.ofNat 64 children.length) ∗ ((out + 8#64) ↦₆₄ data) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗ memRegion s0.sp 96 ∗
            mallocngIface.Block γ data (24 * children.length) ∗
            MallocngEnv mallocngIface γ A tp brkStart b' roots sf ∗ stackFrameAt s0.sp mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  have hreqNat : (BitVec.ofNat 64 (24 * children.length)).toNat = 24 * children.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hfields := nestedInputBudget_fields (children.map Prod.fst)
    (mallocngAllocBudget true (24 * children.length) b)
  have hcost0 : b.peakCost ≤ tierCFundingPeakCost h n := by
    have hh := Nat.le_trans hfields.2.2.2.2.1 hcost
    simp only [mallocngAllocBudget, ↓reduceIte] at hh
    omega
  have hcount0 : b.peakCount ≤ tierCFundingPeakCount h n := by
    have hh := Nat.le_trans hfields.2.2.1 hcount
    simp only [mallocngAllocBudget, ↓reduceIte] at hh
    omega
  have hcall := tierCAllocator_malloc_funded_call
    (nestedPC9.rebase nestedPl9.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    h n sInit s0 γ tp brkStart b ivs (24 * children.length) hreq (by rw [hx0]; exact hreqNat)
    hpc hrun hsp hcl hf hcost0 hcount0 hconserve hcover hmapped
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl9.base + 92#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨ivsm, hspm, hcsm, hprocm, hconm, _, hcovm, hmapm, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨⟨hdata, halign, hwrap48, _⟩, hno⟩
  have hwrap : (sm.readReg64 .x0).toNat + 24 * children.length < 2^64 := by omega
  apply SepWP.done hpcm hrunm
  intro hclm
  have h19m : sm.readReg64 .x19 = BitVec.ofNat 64 children.length := hcsm.1.trans hx19
  have h20m : sm.readReg64 .x20 = out := hcsm.2.1.trans hx20
  have h23m : sm.readReg64 .x23 = borrowed := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have htail := nestedInput_funded_copy_return h n sInit γ entry sm children out borrowed (sm.readReg64 .x0)
    tp brkStart (mallocngAllocBudget true (24 * children.length) b) ivsm hne hb hchildren hdata
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) rfl h19m h20m h23m hvm hclm hf hcost hcount hconm hcovm hmapm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ ?_
  · rw [hspm]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hprocf, hconf, roots, hcovf, hmapf, hnof, copies, hcopies, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨by simpa only [hspm] using hspf, hcsf, hproc, hconf, roots, hcovf, hmapf, heapVecU8_noOrphan_trans hno hnof,
      sm.readReg64 .x0, copies, hdata, halign, hwrap, hcopies, Entails.trans hR ?_⟩
    rw [hspm]
    exact Entails.refl _
  · intro sf R hs ho
    exact ho

end CaseStudies.AlloyRlp.Proofs
