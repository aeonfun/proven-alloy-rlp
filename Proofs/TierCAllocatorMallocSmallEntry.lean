/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocLarge

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev tierCSmallEntryMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSmallEntry 27 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 278 rebase rho sub [0 → 60]

private theorem stackFrame_704_split_prologue (s0 : State) :
    stackFrame s0 704 =
      ((∃∗ v29 : BitVec 64, (s0.sp - 80#64) ↦₆₄ v29) ∗
       (∃∗ v30 : BitVec 64, ((s0.sp - 80#64) + 8#64) ↦₆₄ v30) ∗
       memRegion ((s0.sp - 80#64) + 16#64) 64 ∗
       stackFrameAt (s0.sp - 80#64) 624) := by
  let sp1 := s0.sp - 80#64
  have hSplit : stackFrame s0 704 = (memRegion sp1 80 ∗ stackFrameAt sp1 624) := by
    unfold stackFrame
    rw [← stackFrameAt_eq_memRegion s0.sp 704, show (704 : Nat) = 80 + 624 from rfl,
        stackFrameAt_split s0.sp 80 624, stackFrameAt_eq_memRegion s0.sp 80]
  rw [hSplit,
      memRegion_split' (b := sp1) (b' := sp1 + 8#64) (n := 8) (k := 72) rfl rfl (by decide),
      memRegion_split' (b := sp1 + 8#64) (b' := sp1 + 16#64) (n := 8) (k := 64) rfl (by bv_lin) (by decide),
      memRegion_eight sp1, memRegion_eight (sp1 + 8#64)]
  simp only [sepConj_assoc]; rfl

private theorem memRegion_64_unpack (sp1 : BitVec 64) :
    memRegion (sp1 + 16#64) 64 =
      ((∃∗ v19 : BitVec 64, (sp1 + 16#64) ↦₆₄ v19) ∗
       (∃∗ v20 : BitVec 64, (sp1 + 24#64) ↦₆₄ v20) ∗
       (∃∗ v21 : BitVec 64, (sp1 + 32#64) ↦₆₄ v21) ∗
       (∃∗ v22 : BitVec 64, (sp1 + 40#64) ↦₆₄ v22) ∗
       (∃∗ v23 : BitVec 64, (sp1 + 48#64) ↦₆₄ v23) ∗
       (∃∗ v24 : BitVec 64, (sp1 + 56#64) ↦₆₄ v24) ∗
       (∃∗ v25 : BitVec 64, (sp1 + 64#64) ↦₆₄ v25) ∗
       (∃∗ vPad : BitVec 64, (sp1 + 72#64) ↦₆₄ vPad)) := by
  rw [memRegion_split' (b := sp1 + 16#64) (b' := sp1 + 24#64) (n := 8) (k := 56) rfl (by bv_lin) (by decide),
      memRegion_split' (b := sp1 + 24#64) (b' := sp1 + 32#64) (n := 8) (k := 48) rfl (by bv_lin) (by decide),
      memRegion_split' (b := sp1 + 32#64) (b' := sp1 + 40#64) (n := 8) (k := 40) rfl (by bv_lin) (by decide),
      memRegion_split' (b := sp1 + 40#64) (b' := sp1 + 48#64) (n := 8) (k := 32) rfl (by bv_lin) (by decide),
      memRegion_split' (b := sp1 + 48#64) (b' := sp1 + 56#64) (n := 8) (k := 24) rfl (by bv_lin) (by decide),
      memRegion_split' (b := sp1 + 56#64) (b' := sp1 + 64#64) (n := 8) (k := 16) rfl (by bv_lin) (by decide),
      memRegion_split' (b := sp1 + 64#64) (b' := sp1 + 72#64) (n := 8) (k := 8) rfl (by bv_lin) (by decide),
      memRegion_eight (sp1 + 16#64), memRegion_eight (sp1 + 24#64),
      memRegion_eight (sp1 + 32#64), memRegion_eight (sp1 + 40#64),
      memRegion_eight (sp1 + 48#64), memRegion_eight (sp1 + 56#64),
      memRegion_eight (sp1 + 64#64), memRegion_eight (sp1 + 72#64)]

/-- Real malloc prologue and small dispatch, including every saved-register
store. Exact permissions and physical capacity survive, and the real saved
frame needed by the complete large branch is returned. -/
theorem tierCAllocatorVm_malloc_small_entry [RlpTierCHeapPlaced]
    (s0 : State) (req : Nat)
    (hsmall : req ≤ 131051) (hreq : req ≤ MallocngMaxAllocSize)
    (h0 : (s0.readReg64 .x0).toNat = req)
    (hpc : s0.pc = tierCSmallEntryPl27.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (tierCSmallEntryPC27.rebase tierCSmallEntryPl27.base (fun _ => none))
      (tierCSmallEntryPl27.base + 60#64) s0 (stackFrame s0 704)
      (fun sf Q => sf.sp = s0.sp - 80#64 ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        MallocngProcPreserved s0 sf ∧ MallocImplUntouchedCS s0 sf ∧
        (sf.readReg64 .x20).toNat = req ∧
        (Q ⊢ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624)) := by
  have hReq64 : req < 2^64 := h0 ▸ (s0.readReg64 .x0).isLt
  have hMax64 : MallocngMaxAllocSize < 2^64 := by rw [mallocngMaxAllocSize_eq]; decide
  have hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 req := by rw [← h0]; simp
  have hMaxVal : (9223372036854771710#64 : BitVec 64) = BitVec.ofNat 64 MallocngMaxAllocSize := by
    rw [mallocngMaxAllocSize_eq]
  have hspAlign : s0.sp &&& 15#64 = 0#64 := by
    simpa only [State.spAligned, beq_iff_eq] using hsp
  have hsp1 : ((s0.sp - 80#64) &&& 15#64 == 0#64) = true := sp_sub_80_aligned hspAlign
  have hpc0 : s0.pc = tierCSmallEntryPl27.base + 0#64 := by simpa using hpc
  rw [stackFrame_704_split_prologue s0]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro v29
  apply SepWP.exists_elim; intro v30
  wp_stp64_perm m1 hm1
  wp_steps 5
  wp_if hHiMax
  · have hGt : MallocngMaxAllocSize < req := by
      rw [hMaxVal, BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hMax64, Nat.mod_eq_of_lt hReq64] at hHiMax
      exact hHiMax
    omega
  · generalize hsp_eq : s0.sp - 80#64 = sp1 at hsp1 ⊢
    rw [memRegion_64_unpack sp1]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
    apply SepWP.exists_elim; intro v19
    apply SepWP.exists_elim; intro v20
    apply SepWP.exists_elim; intro v21
    apply SepWP.exists_elim; intro v22
    apply SepWP.exists_elim; intro v23
    apply SepWP.exists_elim; intro v24
    apply SepWP.exists_elim; intro v25
    apply SepWP.exists_elim; intro vPad
    wp_stp64_perm m2 hm2
    wp_steps 2
    wp_stp64_perm m3 hm3
    wp_steps 2
    wp_stp64_perm m4 hm4
    wp_str64_perm m5 hm5
    wp_step
    wp_if hHiLarge
    · have hGt : 131051 < req := by
        rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 131051 < 2^64), Nat.mod_eq_of_lt hReq64] at hHiLarge
        exact hHiLarge
      omega
    · apply SepWP.done
      · simp only [arm64_norm]
      · exact hrun
      · refine ⟨by simp only [arm64_norm], rfl,
          hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))), rfl,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨by simp only [arm64_norm], by simp only [arm64_norm],
            by simp only [arm64_norm], by simp [calleeSavedVRegs]⟩,
          by simp only [arm64_norm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hReq64], ?_⟩
        unfold MallocImplSavedRegs
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Entails.sepExists_right v19 ?_
        sep_entail

end CaseStudies.AlloyRlp.Proofs
