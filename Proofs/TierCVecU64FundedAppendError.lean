module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedAppendErrorOwned
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendErrorModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Arbitrary accepted scalar prefixes followed by a reviewed failure execute
through every directly funded real growth, the failed scalar and full callee RET. The returned
RawVec owns exactly the accepted words and every spare byte, with the exact
interleaved allocation history and transitive no-orphan environment. -/
theorem tierCVecU64_append_growing_error_funded [RlpTierCHeapPlaced] (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit entry : State)
    (fuel : Nat) (bytes : List UInt8) (e : DecodeError)
    (he : decodeUIntItems 8 fuel bytes = .error e) (hfuel : bytes.length ≤ fuel)
    (s0 : State) (used : Nat) (bs : List (BitVec 8))
    (out vec p oldData tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit)
    (hlen : bs.length = 8 * used) (htotal : used + bytes.length ≤ n) (hb : bytes.length < 2^64)
    (hin : p.toNat + bytes.length ≤ 2^64) (hsps : 112 ≤ s0.sp.toNat)
    (hwf : tierCVecCapacity 4 0 used ≠ 0 →
      (MallocngTightInitBlock γ 16).pureWf oldData (8 * tierCVecCapacity 4 0 used, bs))
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx2 : s0.readReg64 .x2 = vec) (hx21 : s0.readReg64 .x21 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx19 : s0.readReg64 .x19 = 1#64)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hBudget : TierCU64AppendFundingState h n used b)
    (hcon : physPlusRw s0 = physPlusRw sInit) (hcov : HeapRwCover sInit.mem s0.mem ivs)
    (hmap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let accepted := tierCU64AppendAccepted fuel bytes
    let capacity := tierCVecCapacity 4 0 used
    let newCapacity := tierCVecCapacity 4 0 (used + accepted.length)
    let stored := bs ++ tierCU64AppendValueBytes accepted
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((tierCU64AppendLocals s0.sp vec p oldData capacity used bytes.length ∗ inputBytes p bytes ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp oldData (8 * capacity, bs)) ∗ MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes) ∗
        memRegion s0.sp 8 ∗ memRegion (s0.sp + 24#64) 24 ∗
        tierCU64AppendSaved s0.sp entry ∗ memRegion out 24)
      (fun sf Q => sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧ ∃ data : BitVec 64,
        (newCapacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf data (8 * newCapacity, stored)) ∧
        ∃ index : Nat, index < 8 ∧ scalarErrorCode index = e.code ∧
        (Q ⊢ memRegion s0.sp 112 ∗ (out ↦₆₄ BitVec.ofNat 64 index) ∗ memRegion (out + 8#64) 16 ∗
          inputBytes p bytes ∗
          (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 (used + accepted.length)) ∗
          (if newCapacity = 0 then emp else (MallocngTightInitBlock γ 16).interp data (8 * newCapacity, stored)) ∗
          memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
          stackFrameAt (s0.sp - 112#64) mallocngStackBytes ∗
          MallocngEnv mallocngIface γ A tp brkStart (tierCU64AppendRunBudget used bs accepted b) roots sf))
      := by
  dsimp only
  induction fuel generalizing bytes s0 used bs p oldData b ivs with
  | zero =>
    have hz : bytes = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hz, decodeUIntItems] at he
  | succ fuel ih =>
    have hne : bytes ≠ [] := by intro hz; simp [hz, decodeUIntItems] at he
    cases bytes with
    | nil => exact False.elim (hne rfl)
    | cons first tail =>
      rcases tierCU64Append_items_error fuel first tail e he with hc | ⟨value, consumed, hc, ht⟩
      · have ht := tierCVecU64_append_error_owned_tight γ entry s0 first tail out vec p oldData tp brkStart
          (tierCVecCapacity 4 0 used) used bs b ivs e hc hb hin (by omega)
          hpc hrun hsp hx0 hx8 hx19 hx24 hx25 hx26 hx27 hx28 hv hcl
        simp only [tierCU64AppendAccepted, hc] at *
        refine SepWP.mono ht ?_
        intro sf Q hpcf hrunf hf
        rcases hf with ⟨hvm, hspf, hcsf, hprocf, index, hi, hcode, hQ⟩
        refine ⟨hspf, hcsf, hprocf,
          (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hcon),
          ivs, heapRwCover_of_perm _ _ _ ivs hcov (congrFun hvm.2.1),
          (by simpa only [hvm.2.1] using hmap),
          VerifiedLibraries.Mallocng.Proofs.LibcFreeH.noOrphanMappings_refl_of_perm_eq hvm.2.1,
          oldData, by simpa using hwf, index, hi, hcode, by simpa [tierCU64AppendRunBudget] using hQ⟩
      ·
        have hp := heap_uint_progress 8 (first :: tail) value consumed hc
        have htail : (first :: tail).drop consumed ≠ [] := by intro hz; simp [hz, decodeUIntItems] at ht
        have hremaining : ((first :: tail).drop consumed).length ≠ 0 := by
          intro hz; exact htail (List.length_eq_zero_iff.mp hz)
        have hcapbounds := tierCVecCapacity_fresh_bounds 4 (by decide) used
        have hcap : 8 * tierCVecCapacity 4 0 used < 2^64 := by
          have hm := hfit.1
          change 16 * n + 32 ≤ 0x7fffffffffffeffe at hm
          omega
        have hs := tierCVecU64_append_step_funded γ h n sInit s0 first tail value consumed
          vec p oldData tp brkStart (tierCVecCapacity 4 0 used) used bs b ivs hc hfit
          (by omega) hlen hcapbounds.1 hcap hwf hb hpc hrun hsp hx2 hx21 hx8 hcl hBudget.2.2.2.2.2 hBudget.2.2.2.1 hcon hcov hmap
        dsimp only at hs
        rw [tierCU64AppendNextCapacity_reviewed] at hs
        simp only [hremaining, ↓reduceIte] at hs
        apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl0.base + 340#64) hcl
        refine heapVecU8_seq_frame hs ?_
        intro sm Q hpcm hrunm hm
        rcases hm with ⟨h8m, _, hstablem, hconm, hresm, rootsm, hcovm, hmapm, hnom, data, hwfm, hQ⟩
        have hspm := hstablem.1
        have hnextpos : tierCVecCapacity 4 0 (used + 1) ≠ 0 := by
          have hn := (tierCVecCapacity_fresh_bounds 4 (by decide) (used + 1)).1
          omega
        apply SepWP.done hpcm hrunm
        intro hclm
        have hnewin : (p + BitVec.ofNat 64 consumed).toNat + ((first :: tail).drop consumed).length ≤ 2^64 := by
          have hrempos := List.length_pos_iff.mpr htail
          simp only [List.length_drop] at hrempos ⊢
          have hsum : p.toNat + consumed < 2^64 := by omega
          have hadd : (p + BitVec.ofNat 64 consumed).toNat = p.toNat + consumed := by bv_arith
          rw [hadd]; omega
        have hl := ih ((first :: tail).drop consumed) ht (by simp only [List.length_drop]; omega) sm (used + 1)
          (bs ++ unpack64 (BitVec.ofNat 64 value)) (p + BitVec.ofNat 64 consumed) data
          (tierCU64AppendNextBudget (tierCVecCapacity 4 0 used) used bs b) rootsm
          (by simp only [List.length_append, unpack64_length]; omega)
          (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)
          hnewin (by simpa only [hspm] using hsps) (fun _ => hwfm) hpcm hrunm
          (by simpa only [State.spAligned, hspm] using hsp)
          (by unfold tierCU64AppendStable at hstablem; simp_all)
          (by unfold tierCU64AppendStable at hstablem; simp_all)
          (by unfold tierCU64AppendStable at hstablem; simp_all) h8m
          (by unfold tierCU64AppendStable at hstablem; simp_all)
          (by unfold tierCU64AppendStable at hstablem; simp_all)
          (by unfold tierCU64AppendStable at hstablem; simp_all)
          (by unfold tierCU64AppendStable at hstablem; simp_all)
          (by unfold tierCU64AppendStable at hstablem; simp_all)
          (by unfold tierCU64AppendStable at hstablem; simp_all)
          (by unfold tierCU64AppendStable at hstablem; simp_all) hclm (tierCU64Append_funding_step h n used bs b hBudget (by omega)) hconm hcovm hmapm
        refine SepWP.mono (SepWP.weaken_pre (by
          apply Entails.trans (sepConj_mono_left hQ)
          rw [nestedVec_input_split p (first :: tail) consumed hp.2.1, hspm]
          simp only [hnextpos, ↓reduceIte]
          try dsimp only [MallocngTightInitBlock]
          sep_entail)
          (heapVecU8_frame (F := inputBytes p ((first :: tail).take consumed)) hl)) ?_
        · intro sf R hpcf hrunf hf
          rcases hf with ⟨R', ⟨hspf, hcsf, hprocf, hconf, rootsf, hcovf, hmapf, hnof, data', hwff, index, hi, hcode, hR'⟩, hR⟩
          have hproc : MallocngProcPreserved s0 sf := by
            unfold tierCU64AppendStable MallocngProcPreserved at *; simp_all
          simp only [tierCU64AppendAccepted, hc]
          refine ⟨by simpa only [hspm] using hspf, hcsf, hproc, hconf, rootsf, hcovf, hmapf, tierCAllocator_noOrphan_trans hnom hnof, data', ?_, index, hi, hcode, ?_⟩
          · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1,
              tierCU64AppendValueBytes_cons, List.append_assoc] using hwff
          · apply Entails.trans hR
            apply Entails.trans (sepConj_mono_left hR')
            rw [hspm]
            simp only [List.length_cons, tierCU64AppendValueBytes_cons, tierCU64AppendRunBudget,
              List.append_assoc]
            have hlength : used + 1 + (tierCU64AppendAccepted fuel ((first :: tail).drop consumed)).length =
                used + ((tierCU64AppendAccepted fuel ((first :: tail).drop consumed)).length + 1) := by omega
            rw [hlength]
            rw [nestedVec_input_split p (first :: tail) consumed hp.2.1]
            sep_entail

end CaseStudies.AlloyRlp.Proofs
