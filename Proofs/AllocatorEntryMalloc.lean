module

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


public import ProofLib.CType
import all ProofLib.CType
public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocMallocImplProof
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocMallocImplProof
public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocAllocMetaFullProof
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocAllocMetaFullProof
public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocAllocSlotProof
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocAllocSlotProof
public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryRestrictedLoading
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryRestrictedLoading
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
import all CaseStudies.AlloyRlp.Spec.AllocatorContract
public import VerifiedLibraries.Mallocng.Spec.Top
import all VerifiedLibraries.Mallocng.Spec.Top
public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocTokens
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocTokens
public import VerifiedLibraries.Mallocng.Proofs.PlacedFetch0
import all VerifiedLibraries.Mallocng.Proofs.PlacedFetch0

@[expose] public section

set_option maxHeartbeats 2000000

/-!
# Carried `default_malloc` / `malloc` Entry Proof

Ports the upstream tail-branch wrapper and public ownership bridge to carried loading.
The complete metadata and recursive slot/group proofs discharge the tight implementation
contract. Upstream tight-to-step accounting and OOM conversions then give precisely the
reviewed `AllocatorContract.malloc_ok` clause at every valid extracted placement.
-/

set_option autoImplicit false



namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry.Malloc
open VerifiedLibraries.Mallocng.Proofs CaseStudies.AlloyRlp.Proofs

open Arm64 Arm64.Obj Arm64.CType ProofLib ProofLib.ProgramReflection VerifiedLibraries.Mallocng

/-! ## Tail-branch transfer from `blk04` to `blk09` -/

private theorem b04_tail_to_b09 [HeapAllocatorCarriedPlacement] {spec : Spec Unit}
    (h9 : subroutine_ok (allocatorCarriedBlockProg cmpl 9 Syscall.standard) (cbase 9) (heapCarriedWithCL cmpl spec))
    (hPrePC : ∀ s0 pc', spec.pre () (s0.setPC pc') = spec.pre () s0)
    (hPostPC : ∀ s0 pc' sf, spec.post () (s0.setPC pc') sf = spec.post () s0 sf)
    (hOomPC : ∀ s0 pc' sf, spec.onOom () (s0.setPC pc') sf = spec.onOom () s0 sf)
    (hNoPanic : ∀ s0 sf, spec.onPanic () s0 sf = ⌜False⌝)
    (hNoExit : ∀ code s0 sf, spec.onExit () code s0 sf = ⌜False⌝) :
    subroutine_ok (allocatorCarriedBlockProg cmpl 4 Syscall.standard) (cbase 4) (heapCarriedWithCL cmpl spec) := by
  apply subroutine_ok_of_sepWP_init
  intro u R s0 hpc hrun hpre hspAl0
  cases u
  have hpre_cl : s0.mem ⊨ ⌜heapAllocatorCarried.CodeLoaded cmpl s0.mem⌝ ∗ (spec.pre () s0 ∗ R) := by
    refine Satisfies.mono ?_ hpre
    dsimp only [heapCarriedWithCL]
    rw [sepConj_comm (spec.pre () s0), sepConj_assoc]
    exact Entails.refl _
  rw [satisfies_pure_sepConj] at hpre_cl
  have hcl0 : heapAllocatorCarried.CodeLoaded cmpl s0.mem := hpre_cl.1
  refine ⟨(heapCarriedWithCL cmpl spec).pre () s0, hpre, ?_⟩
  rw [mallocngBlockProg_eq_b04]
  have hpc0 : s0.pc = cbase 4 + 0#64 := by rw [hpc, BitVec.add_zero]
  generalize hb_eq : cbase 4 = b4 at hpc0 ⊢
  have hb4 : CarriedBlkBase 4 b4 := hb_eq.symm
  have hb4Pl : MallocEntryBlockBase b4 := hb4
  wp_step
  subst hb_eq
  have hTarget9 : cbase 4 + (cbase 9 - cbase 4) = cbase 9 := by bv_arith
  rw [heapCarriedPl4_base, heapCarriedMpl_eq, hTarget9]
  refine sepWP_of_other_mallocng_block (j := 9) (svc := Syscall.standard) (by decide) hcl0
    (fun pc => externAt?_placedProgram_rebase_none _ _ _ _ pc) rfl ?_
  refine SepWP.call_subroutine_frame (F := emp) (x := ()) (ret_pc := s0.readReg64 .lr) h9
    rfl hrun hspAl0 rfl
    (fun R' hm => ?_)
    (fun R' sf _ hp => by
      dsimp only [heapCarriedWithCL] at hp
      rw [hNoPanic] at hp
      exact not_satisfies_false_sepConj hp)
    (fun R' code sf _ he => by
      dsimp only [heapCarriedWithCL] at he
      rw [hNoExit] at he
      exact not_satisfies_false_sepConj he)
    (fun sf hpc_f hrun_f hsp_f hcs_f => ?_)
    (fun R' sf _ ho => ?_)
  · dsimp only [heapCarriedWithCL] at hm ⊢
    rw [hPrePC]
    simpa [emp_sepConj] using hm
  · refine SepWP.done hpc_f hrun_f ⟨?_, hsp_f, hcs_f⟩
    intro hm
    dsimp only [heapCarriedWithCL] at hm ⊢
    rw [hPostPC] at hm
    simpa [sepConj_emp] using hm
  · dsimp only [heapCarriedWithCL] at ho ⊢
    rw [hOomPC] at ho
    simpa [emp_sepConj] using ho

/-! ## Internal `DefaultMallocPlacedStmt` contracts -/

theorem placed_defaultMalloc24_of_impl (hImpl24 : LibcMallocImplPlaced24B2Stmt) :
    ∀ [HeapAllocatorCarriedPlacement]
      (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
      (ivs0 : List (BitVec 64 × Nat)) (req : Nat),
      subroutine_ok (allocatorCarriedBlockProg cmpl 4 Syscall.standard) (cbase 4)
        (libcMallocImplPlacedSpec24B2 γ tp brkStart b ivs0 req) := by
  intro _ γ tp brkStart b ivs0 req
  exact b04_tail_to_b09 (hImpl24 γ tp brkStart b ivs0 req)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl)

theorem placed_defaultMalloc24_ok
    (hMeta : AllocMetaPlacedFullStmt) (hSlot : AllocSlotPlacedFullStmt)
    (hMetaInv : MallocngMetaCountInv) :
    ∀ [HeapAllocatorCarriedPlacement]
      (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
      (ivs0 : List (BitVec 64 × Nat)) (req : Nat),
      subroutine_ok (allocatorCarriedBlockProg cmpl 4 Syscall.standard) (cbase 4)
        (libcMallocImplPlacedSpec24B2 γ tp brkStart b ivs0 req) :=
  placed_defaultMalloc24_of_impl (placed_libcMallocImpl24B2_ok hMeta hSlot hMetaInv)

theorem placed_defaultMalloc_tight_of_impl (hImpl : LibcMallocImplPlacedTightStmt) :
    DefaultMallocPlacedTightStmt := by
  intro _ γ tp brkStart b ivs0 req
  exact b04_tail_to_b09 (hImpl γ tp brkStart b ivs0 req)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl)

theorem placed_defaultMalloc_tok_of_impl {B : GhostName → BitVec 64 → Nat → Nat → SepProp}
    (hImpl : LibcMallocImplPlacedTokStmt B) : DefaultMallocPlacedTokStmt B := by
  intro _ γ tp brkStart b ivs0 req
  exact b04_tail_to_b09 (hImpl γ tp brkStart b ivs0 req)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl)

theorem placed_defaultMalloc_of_impl (hImpl : LibcMallocImplPlacedStmt) :
    DefaultMallocPlacedStmt := by
  intro _ γ tp brkStart b ivs0 req
  exact b04_tail_to_b09 (hImpl γ tp brkStart b ivs0 req)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl)

theorem placed_defaultMalloc_ok
    (hMeta : AllocMetaPlacedFullStmt) (hSlot : AllocSlotPlacedFullStmt)
    (hMetaInv : MallocngMetaCountInv) : DefaultMallocPlacedStmt :=
  placed_defaultMalloc_of_impl (placed_libcMallocImpl_ok hMeta hSlot hMetaInv)

theorem placed_defaultMalloc24_uncond_ok
    (hMeta : AllocMetaPlacedFullStmt) (hSlot : AllocSlotPlacedFullStmt) :
    ∀ [HeapAllocatorCarriedPlacement]
      (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
      (ivs0 : List (BitVec 64 × Nat)) (req : Nat),
      subroutine_ok (allocatorCarriedBlockProg cmpl 4 Syscall.standard) (cbase 4)
        (libcMallocImplPlacedSpec24B2 γ tp brkStart b ivs0 req) :=
  placed_defaultMalloc24_of_impl (placed_libcMallocImpl24B2_uncond_ok hMeta hSlot)

theorem placed_defaultMalloc_uncond_ok
    (hMeta : AllocMetaPlacedFullStmt) (hSlot : AllocSlotPlacedFullStmt) : DefaultMallocPlacedStmt :=
  placed_defaultMalloc_of_impl (placed_libcMallocImpl_uncond_ok hMeta hSlot)

/-! ## Bridge to public `mallocngMallocSpec` -/

private theorem stackFrameAt_1024_split (s0 : State) :
    stackFrameAt s0.sp mallocngStackBytes =
      (stackFrame s0 704 ∗ stackFrameAt (s0.sp - 704#64) 320) := by
  change stackFrameAt s0.sp (704 + 320) = _
  rw [stackFrameAt_split s0.sp 704 320, stackFrameAt_eq_memRegion s0.sp 704]

private theorem mallocPlaced_success_post_entails [HeapAllocatorCarriedPlacement]
    {B : GhostName → BitVec 64 → Nat → Nat → SepProp}
    (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs0 : List (BitVec 64 × Nat)) (req : BitVec 64) (s0 sf : State)
    (hReq : req.toNat ≤ MallocngMaxAllocSize) :
    let ok := decide (req.toNat ≤ MallocngMaxAllocSize)
    let bf := mallocngAllocBudget ok req.toNat b
    (∃∗ p : BitVec 64,
     ∃∗ bs : List (BitVec 8),
     ∃∗ st' : MallocngSt,
       ⌜sf.readReg64 .x0 = p ∧
        sf.tpidrEl0 = tp ∧ sf.brkStart = brkStart ∧
        MallocngBlockWf p req.toNat ∧
        bs.length = req.toNat ∧
        MallocngNoOrphanMappings ivs0 (dynamicRootRegions st') s0.mem sf.mem ∧
        MallocngCountIvsWF bf (dynamicRootRegions st') st' ∧
        ∃ g' ∈ st'.groups, ∃ idx : Nat, ∃ hIdx : idx < g'.slots.length,
          g'.slots[idx]'hIdx = .liveUser p req.toNat (max req.toNat VerifiedLibraries.Mallocng.MallocngMinBlockCost) ∧
          p.toNat - (g'.slotStart idx).toNat ≤ 255 * 16 ∧
          (g'.isMmapped = true → bs = List.replicate req.toNat 0#8)⌝ ∗
       MallocngRoTablesA caddrs ∗
       MallocngCoreStA γ caddrs brkStart sf.brk bf.liveCost bf.peakCost st' ∗
       MallocngRuntime caddrs tp ∗
       (p ↦ₛ bs) ∗
       B γ p req.toNat 16) ⊢
      ⌜(OptOwn (MallocngTokBlock (B γ))).pureWf (sf.readReg64 .x0)
        (if ok then some (req.toNat, 16) else none)⌝ ∗
      (OptOwn (MallocngTokBlock (B γ))).interp (sf.readReg64 .x0)
        (if ok then some (req.toNat, 16) else none) ∗
      MallocngPostEnv mallocngIface γ caddrs tp brkStart bf ivs0 s0 sf := by
  intro ok bf
  have hOkTrue : ok = true := decide_eq_true hReq
  apply Entails.sepExists_elim; intro p
  apply Entails.sepExists_elim; intro bs
  apply Entails.sepExists_elim; intro st'
  apply Entails.pure_left
  rintro ⟨hx0_f, htp_f, hbrkS_f, ⟨hp_ne, hp_al, hp_48, _⟩, hbs_len, hNoOrph, hCnt, _⟩
  have hp_64 : p.toNat + req.toNat < 2 ^ 64 := by omega
  rw [hOkTrue]
  simp only [↓reduceIte, OptOwn_pureWf_some, OptOwn_interp_some, MallocngTokBlock]
  rw [hx0_f]
  refine Entails.pure_right ⟨hp_ne, hp_ne, hp_al, hp_64⟩ ?_
  have hBsReg : (p ↦ₛ bs) ⊢ memRegion p req.toNat := by
    rw [← hbs_len]
    exact pointsToBytes_entails_memRegion p bs
  have hPostEnv :
      MallocngRoTablesA caddrs ∗
        MallocngCoreStA γ caddrs brkStart sf.brk bf.liveCost bf.peakCost st' ∗
        MallocngRuntime caddrs tp ⊢
        MallocngPostEnv mallocngIface γ caddrs tp brkStart bf ivs0 s0 sf := by
    unfold MallocngPostEnv MallocngEnv
    refine Entails.trans ?_ (Entails.sepExists_intro (dynamicRootRegions st'))
    refine Entails.pure_right hNoOrph (Entails.pure_right ⟨htp_f, hbrkS_f⟩ ?_)
    change _ ⊢ MallocngHeapImpl γ caddrs tp brkStart sf.brk bf (dynamicRootRegions st')
    rw [MallocngHeapImpl_eq, MallocngCoreImpl_eq]
    have hCoreBody :
        MallocngCoreStA γ caddrs brkStart sf.brk bf.liveCost bf.peakCost st' ⊢
          ∃∗ st : MallocngSt,
            ⌜MallocngCountIvsWF bf (dynamicRootRegions st') st⌝ ∗
            MallocngCoreStA γ caddrs brkStart sf.brk bf.liveCost bf.peakCost st :=
      Entails.trans (Entails.pure_right hCnt (Entails.refl _))
        (Entails.sepExists_intro
          (P := fun st =>
            ⌜MallocngCountIvsWF bf (dynamicRootRegions st') st⌝ ∗
            MallocngCoreStA γ caddrs brkStart sf.brk bf.liveCost bf.peakCost st) st')
    refine Entails.trans (sepConj_mono_right (sepConj_mono_left hCoreBody)) ?_
    generalize MallocngRoTablesA caddrs = pRo,
      (∃∗ st : MallocngSt,
        ⌜MallocngCountIvsWF bf (dynamicRootRegions st') st⌝ ∗
        MallocngCoreStA γ caddrs brkStart sf.brk bf.liveCost bf.peakCost st) = pEx,
      MallocngRuntime caddrs tp = pRt
    exact Entails.of_eq (by ac_rfl)
  have hRearr :
      MallocngRoTablesA caddrs ∗
        MallocngCoreStA γ caddrs brkStart sf.brk bf.liveCost bf.peakCost st' ∗
        MallocngRuntime caddrs tp ∗
        (p ↦ₛ bs) ∗
        B γ p req.toNat 16 =
      (B γ p req.toNat 16 ∗ (p ↦ₛ bs)) ∗
        (MallocngRoTablesA caddrs ∗
         MallocngCoreStA γ caddrs brkStart sf.brk bf.liveCost bf.peakCost st' ∗
         MallocngRuntime caddrs tp) := by
    generalize MallocngRoTablesA caddrs = pRo,
      MallocngCoreStA γ caddrs brkStart sf.brk bf.liveCost bf.peakCost st' = pCr,
      MallocngRuntime caddrs tp = pRt,
      (p ↦ₛ bs) = pBs,
      B γ p req.toNat 16 = pBlk
    ac_rfl
  rw [hRearr]
  exact sepConj_mono (sepConj_mono_right hBsReg) hPostEnv

private theorem mallocPlaced_withCL_tok_of_defaultMalloc [HeapAllocatorCarriedPlacement]
    {B : GhostName → BitVec 64 → Nat → Nat → SepProp} (hDef : DefaultMallocPlacedTokStmt B) (γ : GhostName) :
    subroutine_ok (allocatorCarriedBlockProg cmpl 4 Syscall.standard) (cbase 4)
      (heapCarriedWithCL cmpl (mallocngMallocTokSpec B Syscall.standard γ caddrs (cbase 4))) := by
  apply subroutine_ok_of_sepWP_init
  intro x R s0 hpc hrun hpre hspAl0
  rcases x with ⟨req, sp, tp, brkStart, b, ivs0⟩
  have hPurePre : s0.readReg64 .x0 = req ∧ s0.sp = sp := by
    have hp := hpre
    dsimp only [heapCarriedWithCL, mallocngMallocTokSpec] at hp
    rw [sepConj_assoc, sepConj_assoc, satisfies_pure_sepConj] at hp
    have hp1 := hp.1
    simp only [ctype_simp, and_true] at hp1
    exact hp1
  rcases hPurePre with ⟨hx0, hsp⟩
  subst hsp
  refine ⟨(heapCarriedWithCL cmpl (mallocngMallocTokSpec B Syscall.standard γ caddrs (cbase 4))).pre
    (req, s0.sp, tp, brkStart, b, ivs0) s0, hpre, ?_⟩
  refine SepWP.call_subroutine_frame
    (F := stackFrameAt (s0.sp - 704#64) 320)
    (x := ()) (ret_pc := s0.readReg64 .lr)
    (hDef γ tp brkStart b ivs0 req.toNat)
    hpc hrun hspAl0 rfl
    (fun R' hm => ?_)
    (fun R' sf _ hp => by
      dsimp only [heapCarriedWithCL, libcMallocImplPlacedTokSpec] at hp
      exact not_satisfies_false_sepConj hp)
    (fun R' code sf _ he => by
      dsimp only [heapCarriedWithCL, libcMallocImplPlacedTokSpec] at he
      exact not_satisfies_false_sepConj he)
    (fun sf hpc_f hrun_f hsp_f hcs_f => ?_)
    (fun R' sf _ ho => ?_)
  · rw [← sepConj_assoc]
    refine Satisfies.mono (sepConj_mono_left ?_) hm
    dsimp only [heapCarriedWithCL, mallocngMallocTokSpec, libcMallocImplPlacedTokSpec]
    simp only [ctype_simp]
    rw [stackFrameAt_1024_split s0, sepConj_assoc]
    apply Entails.pure_left; intro _
    have hx0_nat : (s0.readReg64 .x0).toNat = req.toNat := by rw [hx0]
    refine Entails.trans (Entails.pure_right hx0_nat (Entails.refl _)) ?_
    generalize ⌜(s0.readReg64 .x0).toNat = req.toNat⌝ = pReq,
      MallocngEnv mallocngIface γ caddrs tp brkStart b ivs0 s0 = pEnv,
      stackFrame s0 704 = pSf1,
      stackFrameAt (s0.sp - 704#64) 320 = pSf2,
      ⌜heapAllocatorCarried.CodeLoaded cmpl s0.mem⌝ = pCl
    exact Entails.of_eq (by ac_rfl)
  · refine SepWP.done hpc_f hrun_f ⟨?_, hsp_f, hcs_f⟩
    intro hm
    refine Satisfies.mono (sepConj_mono_left ?_) hm
    dsimp only [heapCarriedWithCL, mallocngMallocTokSpec, libcMallocImplPlacedTokSpec, MallocngCallAccounting]
    have hPostRearr : ∀ (pAcc pSf1 br pCl pSf2 : SepProp),
        ((pAcc ∗ pSf1 ∗ br) ∗ pCl) ∗ pSf2 = (pAcc ∗ (br ∗ (pSf1 ∗ pSf2))) ∗ pCl := by
      intros; ac_rfl
    rw [hPostRearr]
    refine sepConj_mono_left ?_
    rw [← stackFrameAt_1024_split s0]
    apply Entails.pure_left; intro hAcc
    have hBr :
        (if req.toNat ≤ MallocngMaxAllocSize then
          ∃∗ p : BitVec 64,
          ∃∗ bs : List (BitVec 8),
          ∃∗ st' : MallocngSt,
            ⌜sf.readReg64 .x0 = p ∧
             sf.tpidrEl0 = tp ∧ sf.brkStart = brkStart ∧
             MallocngBlockWf p req.toNat ∧
             bs.length = req.toNat ∧
             MallocngNoOrphanMappings ivs0 (dynamicRootRegions st') s0.mem sf.mem ∧
             MallocngCountIvsWF
               (mallocngAllocBudget (decide (req.toNat ≤ MallocngMaxAllocSize)) req.toNat b)
               (dynamicRootRegions st') st' ∧
             ∃ g' ∈ st'.groups, ∃ idx : Nat, ∃ hIdx : idx < g'.slots.length,
               g'.slots[idx]'hIdx = .liveUser p req.toNat (max req.toNat VerifiedLibraries.Mallocng.MallocngMinBlockCost) ∧
               p.toNat - (g'.slotStart idx).toNat ≤ 255 * 16 ∧
               (g'.isMmapped = true → bs = List.replicate req.toNat 0#8)⌝ ∗
            MallocngRoTablesA caddrs ∗
            MallocngCoreStA γ caddrs brkStart sf.brk
              (mallocngAllocBudget (decide (req.toNat ≤ MallocngMaxAllocSize)) req.toNat b).liveCost
              (mallocngAllocBudget (decide (req.toNat ≤ MallocngMaxAllocSize)) req.toNat b).peakCost st' ∗
            MallocngRuntime caddrs tp ∗
            (p ↦ₛ bs) ∗
            B γ p req.toNat 16
        else
          ⌜sf.readReg64 .x0 = 0#64⌝ ∗
          MallocngPostEnv mallocngIface γ caddrs tp brkStart
            (mallocngAllocBudget (decide (req.toNat ≤ MallocngMaxAllocSize)) req.toNat b)
            ivs0 s0 sf) ⊢
        ⌜(OptOwn (MallocngTokBlock (B γ))).pureWf (sf.readReg64 .x0)
          (if decide (req.toNat ≤ MallocngMaxAllocSize) then some (req.toNat, 16) else none)⌝ ∗
        (OptOwn (MallocngTokBlock (B γ))).interp (sf.readReg64 .x0)
          (if decide (req.toNat ≤ MallocngMaxAllocSize) then some (req.toNat, 16) else none) ∗
        MallocngPostEnv mallocngIface γ caddrs tp brkStart
          (mallocngAllocBudget (decide (req.toNat ≤ MallocngMaxAllocSize)) req.toNat b)
          ivs0 s0 sf := by
      by_cases hReq : req.toNat ≤ MallocngMaxAllocSize
      · have hM := mallocPlaced_success_post_entails (B := B) γ tp brkStart b ivs0 req s0 sf hReq
        dsimp only at hM
        simp only [hReq, ↓reduceIte] at hM ⊢
        exact hM
      · simp only [hReq, decide_false, Bool.false_eq_true, ↓reduceIte,
          OptOwn_pureWf_none, OptOwn_interp_none]
        exact Entails.pure_right trivial (Entails.refl _)
    refine Entails.trans (sepConj_mono_left hBr) ?_
    rw [sepConj_assoc]
    apply Entails.pure_left; intro hPureWf
    refine Entails.pure_right ⟨hPureWf, hAcc⟩ ?_
    rw [sepConj_assoc]
    exact Entails.refl _
  · dsimp only [heapCarriedWithCL, mallocngMallocTokSpec, libcMallocImplPlacedTokSpec] at ho ⊢
    rw [← sepConj_assoc, sepConj_comm _ (stackFrameAt (s0.sp - 704#64) 320), sepConj_assoc] at ho
    exact Satisfies.drop_left ho

/-- The public entry wrapper, preserving carried loading on return. -/
theorem carried_malloc_tight_ok [HeapAllocatorCarriedPlacement] (γ : GhostName) :
    subroutine_ok (allocatorCarriedBlockProg cmpl 4 Syscall.standard) (cbase 4)
      (heapCarriedWithCL cmpl (ToBaseSpec.toSpec
        (mallocngMallocTightSpec mallocngIface Syscall.standard γ caddrs) (cbase 4))) :=
  mallocPlaced_withCL_tok_of_defaultMalloc
    (DefaultMallocPlacedTightStmt.toTok (placed_defaultMalloc_tight_of_impl
      (placed_libcMallocImpl_tight_uncond_ok placed_allocMeta_full_ok
        (placed_allocSlot_full_ok placed_allocMeta_full_ok)))) γ

/-- Convert the upstream tight accounting and terminal OOM conditions to the reviewed public spec. -/
theorem carried_malloc_entry_ok [HeapAllocatorCarriedPlacement] (γ : GhostName) :
    subroutine_ok (allocatorCarriedBlockProg cmpl 4 Syscall.standard) (cbase 4)
      (heapCarriedWithCL cmpl (ToBaseSpec.toSpec
        (allocatorMallocSpec mallocngIface Syscall.standard γ caddrs) (cbase 4))) := by
  refine subroutine_ok_mono (carried_malloc_tight_ok γ) (fun _ _ _ hp => hp)
    (fun _ _ _ _ hq => ?_) (hoom := fun _ _ _ _ ho => ?_)
  · dsimp only [heapCarriedWithCL, mallocngMallocTightSpec, allocatorMallocSpec,
      ToBaseSpec.toSpec] at hq ⊢
    simp only [sepConj_assoc] at hq ⊢
    rw [satisfies_pure_sepConj] at hq ⊢
    exact ⟨⟨hq.1.1, MallocngCallAccounting.tight_to_step hq.1.2⟩, hq.2⟩
  · dsimp only [heapCarriedWithCL, mallocngMallocTightSpec, allocatorMallocSpec,
      ToBaseSpec.toSpec] at ho ⊢
    rw [satisfies_pure_sepConj] at ho ⊢
    exact ⟨ho.1.to_oomCond (Nat.le_refl _), ho.2⟩

end CaseStudies.AlloyRlp.Proofs.AllocatorEntry.Malloc

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs CaseStudies.AlloyRlp.Proofs

/-- Exactly `AllocatorContract.malloc_ok`, for valid extracted placements. -/
theorem allocatorMalloc_ok_of_placeable {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (γ : GhostName) :
    subroutine_ok (VerifiedLibraries.mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 4)
      ((heapAllocatorSparsePlacement mpl).base 4)
      (withStockCL mpl heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorMallocSpec mallocngIface Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
          ((heapAllocatorSparsePlacement mpl).base 4))) := by
  letI : HeapAllocatorCarriedPlacement :=
    { mpl := heapAllocatorSparsePlacement mpl
      svc := Syscall.standard
      placeable := heapAllocatorCarried_placeable hp
      svcValid := mallocngSvcValid_standard }
  exact stockEntry_of_carried hp (by decide) (Malloc.carried_malloc_entry_ok γ)

end CaseStudies.AlloyRlp.Proofs.AllocatorEntry
