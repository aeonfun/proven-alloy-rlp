/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocLargeCore
public import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplHelpers3
public import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplHelpers4
public import VerifiedLibraries.Mallocng.Proofs.PlacedMallocLargeHelpers

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.SepLogic ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCLargeSeqMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCLargeSeq 27 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 278 rebase rho sub
  [512 → 572, 664 → 696]
gen_placed_odd_sites tierCLargeSeqPC27 tierCLargeSeqLib27 tierCLargeSeqTree27
  tierCLargeSeq27_code_eq tierCLargeSeq27_tree_size
  via_placement tierCLargeSeqPl27 tierCLargeSeqPlaceable27 [532 → 532, 548 → 552, 684 → 684]

@[simp, arm64_norm, wp_norm] theorem tierCLargeSeq_libc [RlpTierCHeapPlaced] :
    tierCLargeSeqPl27.ρ "__libc" = nestedMpl.ρ "__libc" := by
  have hl : lookupBlockSym "__libc" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCLargeSeqPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem tierCLargeSeq_context [RlpTierCHeapPlaced] :
    tierCLargeSeqPl27.ρ "__malloc_context" = nestedMpl.ρ "__malloc_context" := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCLargeSeqPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem tierCLargeSeq_lock [RlpTierCHeapPlaced] :
    tierCLargeSeqPl27.ρ "__malloc_lock" = nestedMpl.ρ "__malloc_lock" := by
  have hl : lookupBlockSym "__malloc_lock" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCLargeSeqPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm] theorem tierCLargeSeqPC27_rebase_fetch_0x228 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCLargeSeqPC27.rebase b X).fetch (b + 552#64) =
      some (.addSubImm .W64 .ADD .x2 .x25
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000322#32) (r :=
    { off := 552, kind := .addLo12, sym := "__malloc_context" }) tierCLargeSeqPlaceable27
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCLargeSeq27_code_eq tierCLargeSeq27_tree_size tierCLargeSeqPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCLargeSeq_context] using
      (blk_target_ext_zero (lib := tierCLargeSeqLib27) (pl := tierCLargeSeqPl27)
        (r := { off := 552, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCLargeSeqPC27_rebase_fetch_0x2ac [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCLargeSeqPC27.rebase b X).fetch (b + 684#64) =
      some (.addSubImm .W64 .ADD .x0 .x25
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000320#32) (r :=
    { off := 684, kind := .addLo12, sym := "__malloc_context" }) tierCLargeSeqPlaceable27
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCLargeSeq27_code_eq tierCLargeSeq27_tree_size tierCLargeSeqPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCLargeSeq_context] using
      (blk_target_ext_zero (lib := tierCLargeSeqLib27) (pl := tierCLargeSeqPl27)
        (r := { off := 684, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

private theorem ctxBytes_length (c : CtxFields)
    (hAct : c.active.length = 48) (hUse : c.usageByClass.length = 48)
    (hUnm : c.unmapSeq.length = 32) (hBnc : c.bounces.length = 32) (hPad : c.seqPad.length = 7) :
    c.toBytes.length = 928 := by
  obtain ⟨hPre, hSuf, hEq, _⟩ := ctxBytes_seq_split hAct hUse hUnm hBnc hPad
  have h := congrArg List.length hEq
  simp only [List.length_append, List.length_singleton] at hPre hSuf h
  omega

private theorem unmapSeq_loop_bv (ctx : BitVec 64) (k : Nat) :
    (ctx + BitVec.ofNat 64 (848 + k)) + 1#64 = ctx + BitVec.ofNat 64 (848 + (k + 1)) ∧
    BitVec.ofNat 64 (848 + k) + 1#64 = BitVec.ofNat 64 (848 + (k + 1)) ∧
    (k + 1 < 32 → 880#64 ≠ BitVec.ofNat 64 (848 + (k + 1))) ∧
    (k + 1 = 32 → 880#64 = BitVec.ofNat 64 (848 + (k + 1))) := by
  refine ⟨by bv_omega, by bv_omega, fun hlt => by bv_omega, fun heq => ?_⟩
  have hk : k = 31 := by omega
  subst hk
  bv_omega

set_option maxHeartbeats 400000 in
private theorem unmapSeq_zero_loop [RlpTierCHeapPlaced]
    {s0 : State} {mb : BitVec 64} {req : Nat} {oom : State → SepProp}
    (tail : List (BitVec 8)) :
    ∀ {k : Nat} {s : State} {F : SepProp},
      k + tail.length = 32 →
      1 ≤ tail.length →
      s.pc = tierCLargeSeqPl27.base + 672#64 →
      s.status = .Running →
      s.sp = s0.sp →
      MallocngProcPreserved s0 s →
      MallocImplUntouchedCS s0 s →
      s.readReg64 (.gpr 1#5) = (nestedMpl.ρ "__malloc_context") + BitVec.ofNat 64 (848 + k) →
      s.readReg64 (.gpr 2#5) = (nestedMpl.ρ "__malloc_context") + 880#64 →
      s.readReg64 (.gpr 19#5) = mb →
      s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req →
      s.readReg64 (.gpr 24#5) = pageOf (nestedMpl.ρ "__malloc_lock") →
      s.readReg64 (.gpr 25#5) = pageOf (nestedMpl.ρ "__malloc_context") →
      SepWP (tierCLargeSeqPC27.rebase tierCLargeSeqPl27.base (fun _ => none)) (tierCLargeSeqPl27.base + 688#64) s
        ((((nestedMpl.ρ "__malloc_context") + BitVec.ofNat 64 (848 + k)) ↦ₛ tail) ∗ F)
        (fun s1 P1 =>
          (s1.sp = s0.sp ∧ s1.brk = s.brk ∧ s1.mem.perm = s.mem.perm ∧ s1.physMemAvail = s.physMemAvail ∧
           MallocngProcPreserved s0 s1 ∧ MallocImplUntouchedCS s0 s1 ∧
           s1.readReg64 (.gpr 0#5) = (nestedMpl.ρ "__malloc_context") ∧
           s1.readReg64 (.gpr 19#5) = mb ∧
           s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
           s1.readReg64 (.gpr 24#5) = pageOf (nestedMpl.ρ "__malloc_lock") ∧
           s1.readReg64 (.gpr 25#5) = pageOf (nestedMpl.ρ "__malloc_context")) ∧
          (P1 ⊢ (((nestedMpl.ρ "__malloc_context") + BitVec.ofNat 64 (848 + k)) ↦ₛ List.replicate tail.length 0#8) ∗ F))
        oom := by
  induction tail with
  | nil =>
    intro k s F _ hPos
    simp at hPos
  | cons b0 tail' ih =>
    intro k s F hk hPos hpc hrun hsp hProc hcs hx1 hx2 hx19 hx20 hx24 hx25
    obtain ⟨hPtrNext, hPtrOff, hNeLt, hEq32⟩ := unmapSeq_loop_bv (nestedMpl.ρ "__malloc_context") k
    rw [pointsToBytes_cons, sepConj_assoc]
    wp_str8_perm m1 hm1
    wp_steps 2
    rcases tail' with _ | ⟨b1, rest⟩
    · simp only [List.length_singleton] at hk
      have hEq := hEq32 hk
      wp_if hBr
      · exact False.elim (hBr (by simpa [hx2, hPtrOff] using hEq))
      · wp_step
        apply SepWP.done
        · simp only [arm64_norm]
        · exact hrun
        · refine ⟨⟨by simpa using hsp, rfl, hm1, rfl,
            by dsimp only [MallocngProcPreserved] at hProc ⊢; simp [arm64_norm, hProc],
            untouchedCS_step hcs (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
            by simp, by simp [hx19], by simp [hx20], by simp [hx24], by simp [hx25]⟩, ?_⟩
          simp only [List.length_singleton, List.replicate_succ, List.replicate_zero,
            pointsToBytes_cons, pointsToBytes_nil, sepConj_assoc]
          exact Entails.refl _
    · simp only [List.length_cons] at hk
      have hLt : k + 1 < 32 := by omega
      have hNe := hNeLt hLt
      wp_if hBr
      · rw [hPtrNext]
        have hFrameSwap :
            ((((nestedMpl.ρ "__malloc_context") + BitVec.ofNat 64 (848 + k)) ↦₈ 0#8) ∗
             ((((nestedMpl.ρ "__malloc_context") + BitVec.ofNat 64 (848 + (k + 1))) ↦ₛ (b1 :: rest)) ∗ F)) =
            ((((nestedMpl.ρ "__malloc_context") + BitVec.ofNat 64 (848 + (k + 1))) ↦ₛ (b1 :: rest)) ∗
             ((((nestedMpl.ρ "__malloc_context") + BitVec.ofNat 64 (848 + k)) ↦₈ 0#8) ∗ F)) := by
          generalize (((nestedMpl.ρ "__malloc_context") + BitVec.ofNat 64 (848 + k)) ↦₈ 0#8) = p0,
            (((nestedMpl.ρ "__malloc_context") + BitVec.ofNat 64 (848 + (k + 1))) ↦ₛ (b1 :: rest)) = p1
          ac_rfl
        rw [hFrameSwap]
        refine SepWP.mono
          (ih (k := k + 1)
            (by simp only [List.length_cons]; omega)
            (by simp)
            (by simp only [arm64_norm]) hrun (by simpa using hsp)
            (by dsimp only [MallocngProcPreserved] at hProc ⊢; simp [arm64_norm, hProc])
            (untouchedCS_step hcs (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]))
            (by simp) (by simp [hx2]) (by simp [hx19]) (by simp [hx20])
            (by simp [hx24]) (by simp [hx25]))
          ?_
        rintro s2 P2 _ _ ⟨⟨hsp2, hbrk2, hperm2, hphys2, hProc2, hcs2, hx0_2, hx19_2, hx20_2, hx24_2, hx25_2⟩, hP2⟩
        refine ⟨⟨hsp2, hbrk2, hperm2.trans hm1, hphys2, hProc2, hcs2, hx0_2, hx19_2, hx20_2, hx24_2, hx25_2⟩,
          Entails.trans hP2 ?_⟩
        simp only [List.length_cons, List.replicate_succ, pointsToBytes_cons, ← hPtrNext]
        exact Entails.of_eq (by
          generalize (((nestedMpl.ρ "__malloc_context") + BitVec.ofNat 64 (848 + k)) ↦₈ 0#8) = p0,
            ((((nestedMpl.ρ "__malloc_context") + BitVec.ofNat 64 (848 + k)) + 1#64) ↦ₛ List.replicate (rest.length + 1) 0#8) = p1
          ac_rfl)
      · exfalso
        exact hNe (by simpa [hx2, hPtrOff] using hBr)

private theorem seq_bv_helpers :
    (∀ mb : BitVec 64, mb ≠ BitVec.allOnes 64 → mb + 1#64 ≠ 0#64) ∧
    (∀ b8 : BitVec 8, (BitVec.zeroExtend 32 b8 == 0xff#32) = (b8 == 0xff#8)) ∧
    (∀ b8 : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 32 b8 + 1#32) = b8 + 1#8) := by
  refine ⟨fun mb hne heq => hne ?_, fun b8 => by bv_bits, fun b8 => by bv_bits⟩
  apply BitVec.eq_of_toNat_eq
  have hlt := mb.isLt
  have h0 : (mb + 1#64).toNat = 0 := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_allOnes] at h0 ⊢
  omega

set_option maxHeartbeats 400000 in
/-- Actual large-malloc sequence update, including every iteration of the32byte reset loop. No allocator premise; exact physical reserve and permissions are preserved. -/
theorem tierCAllocatorVm_malloc_large_seq [RlpTierCHeapPlaced]
    {s0 s : State} {F : SepProp} {mb : BitVec 64} {req : Nat}
    {c : CtxFields} {oom : State → SepProp}
    (hAct : c.active.length = 48) (hUse : c.usageByClass.length = 48)
    (hUnm : c.unmapSeq.length = 32) (hBnc : c.bounces.length = 32)
    (hPad : c.seqPad.length = 7)
    (hMbNe1 : mb ≠ BitVec.allOnes 64)
    (hpc : s.pc = tierCLargeSeqPl27.base + 512#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp)
    (hProc : MallocngProcPreserved s0 s) (hcs : MallocImplUntouchedCS s0 s)
    (hx0 : s.readReg64 (.gpr 0#5) = mb)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req) :
    let c' := if c.seq = 0xff#8 then { c with unmapSeq := List.replicate 32 0#8, seq := 1#8 }
              else { c with seq := c.seq + 1#8 }
    SepWP (tierCLargeSeqPC27.rebase tierCLargeSeqPl27.base (fun _ => none)) (tierCLargeSeqPl27.base + 576#64) s
      (((nestedMpl.ρ "__malloc_context") ↦ₛ c.toBytes) ∗ (((nestedMpl.ρ "__libc") + 3#64) ↦₈ 0#8) ∗ F)
      (fun s1 P1 =>
        (s1.sp = s0.sp ∧ s1.brk = s.brk ∧ s1.mem.perm = s.mem.perm ∧ s1.physMemAvail = s.physMemAvail ∧
         MallocngProcPreserved s0 s1 ∧ MallocImplUntouchedCS s0 s1 ∧
         s1.readReg64 (.gpr 19#5) = mb ∧
         s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
         s1.readReg64 (.gpr 24#5) = pageOf (nestedMpl.ρ "__malloc_lock") ∧
         s1.readReg64 (.gpr 25#5) = pageOf (nestedMpl.ρ "__malloc_context")) ∧
        (P1 ⊢ ((nestedMpl.ρ "__malloc_context") ↦ₛ c'.toBytes) ∗ (((nestedMpl.ρ "__libc") + 3#64) ↦₈ 0#8) ∗ F))
      oom := by
  intro c'
  obtain ⟨hCmnNe, _, hAdd1⟩ := seq_bv_helpers
  have hCtxOps := ctxBytes_ops c hAct hUse hUnm hBnc hPad
  have hCtxLen : c.toBytes.length = 928 := ctxBytes_length c hAct hUse hUnm hBnc hPad
  have hGetSeq : c.toBytes.getD 912 0#8 = c.seq := hCtxOps.2.2.2.2.1
  have hGetSeqOpt : c.toBytes[912]?.getD 0#8 = c.seq := by
    simpa only [List.getD_eq_getElem?_getD] using hGetSeq
  have hWriteInc : ByteSlice.write8 c.toBytes 912 (c.seq + 1#8) =
      ({ c with seq := c.seq + 1#8 }).toBytes := hCtxOps.2.2.2.2.2 (c.seq + 1#8)
  generalize hCtxBs : c.toBytes = ctxBs at hCtxLen hGetSeq hGetSeqOpt hWriteInc ⊢
  wp_steps
  wp_if hCmn
  · exact False.elim (hCmnNe mb hMbNe1 (by simpa [hx0] using hCmn))
  wp_steps
  wp_if hSeqFF
  · have hSeqEq : c.seq = 0xff#8 := by
      revert hSeqFF; bv_bits
    dsimp only [c']
    rw [ite_eq_left hSeqEq]
    wp_steps 2
    obtain ⟨hPreLen, hSufLen, hSplitEq, hRejoin⟩ := ctxBytes_seq_split hAct hUse hUnm hBnc hPad
    let pre848 := unpack64 c.secret ++ unpack32 c.initDone ++ unpack32 c.mmapCounter ++
      unpack64 c.freeMetaHead ++ unpack64 c.availMeta ++ unpack64 c.availMetaCount ++
      unpack64 c.availMetaAreaCount ++ unpack64 c.metaAllocShift ++ unpack64 c.metaAreaHead ++
      unpack64 c.metaAreaTail ++ unpack64 c.availMetaAreas ++
      c.active.flatMap unpack64 ++ c.usageByClass.flatMap unpack64
    let suf15 := c.seqPad ++ unpack64 c.brk
    let rest48 := c.bounces ++ [c.seq] ++ suf15
    have hCtxSplit :
        ((nestedMpl.ρ "__malloc_context") ↦ₛ ctxBs) =
          ((((nestedMpl.ρ "__malloc_context") + BitVec.ofNat 64 (848 + 0)) ↦ₛ c.unmapSeq) ∗
           (((nestedMpl.ρ "__malloc_context") ↦ₛ pre848) ∗ (((nestedMpl.ρ "__malloc_context") + 880#64) ↦ₛ rest48))) := by
      have hAssoc : ctxBs = pre848 ++ (c.unmapSeq ++ rest48) := by
        rw [← hCtxBs]; simpa [pre848, rest48, suf15, List.append_assoc] using hSplitEq
      rw [hAssoc, pointsToBytes_append, hPreLen,
          pointsToBytes_append_off (nestedMpl.ρ "__malloc_context") 848 880 c.unmapSeq rest48 (by omega)]
      dsimp only [Nat.add_zero]
      generalize ((nestedMpl.ρ "__malloc_context") ↦ₛ pre848) = pPre,
        (((nestedMpl.ρ "__malloc_context") + 848#64) ↦ₛ c.unmapSeq) = pUnm,
        (((nestedMpl.ρ "__malloc_context") + 880#64) ↦ₛ rest48) = pRest
      ac_rfl
    rw [hCtxSplit, sepConj_assoc, sepConj_assoc]
    refine SepWP.seq_entails_emp
      (unmapSeq_zero_loop (s0 := s0) (mb := mb) (req := req) c.unmapSeq (k := 0)
        (by omega) (by omega)
        (by simp only [arm64_norm]; try bv_lin) hrun (by simpa using hsp)
        (by dsimp only [MallocngProcPreserved] at hProc ⊢; simp [arm64_norm, hProc])
        (untouchedCS_step hcs (by simp [arm64_norm]) (by simp [arm64_norm]) (by simp [arm64_norm]) (by simp [calleeSavedVRegs]))
        (by simp [arm64_norm]) (by simp [arm64_norm]) (by simp [arm64_norm])
        (by simpa [arm64_norm] using hx20) (by simp [arm64_norm]) (by simp [arm64_norm])) ?_
    rintro sL hpcL hrunL ⟨hspL, hbrkL, hpermL, hphysL, hProcL, hcsL, hx0L, hx19L, hx20L, hx24L, hx25L⟩
    let cZero := { c with unmapSeq := List.replicate 32 0#8, seq := c.seq }
    have hCtxRejoin :
        ((((nestedMpl.ρ "__malloc_context") + BitVec.ofNat 64 (848 + 0)) ↦ₛ List.replicate c.unmapSeq.length 0#8) ∗
         (((nestedMpl.ρ "__malloc_context") ↦ₛ pre848) ∗ (((nestedMpl.ρ "__malloc_context") + 880#64) ↦ₛ rest48) ∗
          ((((nestedMpl.ρ "__libc") + 3#64) ↦₈ 0#8) ∗ F))) =
        (((nestedMpl.ρ "__malloc_context") ↦ₛ cZero.toBytes) ∗ (((nestedMpl.ρ "__libc") + 3#64) ↦₈ 0#8) ∗ F) := by
      rw [hUnm]
      have hZeroBytes : cZero.toBytes = pre848 ++ (List.replicate 32 0#8 ++ rest48) := by
        have h1 := (hRejoin c.seq (List.replicate 32 0#8)).symm
        simpa [cZero, pre848, rest48, suf15, List.append_assoc] using h1
      have hSplit2 :
          ((nestedMpl.ρ "__malloc_context") ↦ₛ cZero.toBytes) =
            (((nestedMpl.ρ "__malloc_context") ↦ₛ pre848) ∗
             ((((nestedMpl.ρ "__malloc_context") + 848#64) ↦ₛ List.replicate 32 0#8) ∗ (((nestedMpl.ρ "__malloc_context") + 880#64) ↦ₛ rest48))) := by
        rw [hZeroBytes, pointsToBytes_append, hPreLen,
            pointsToBytes_append_off (nestedMpl.ρ "__malloc_context") 848 880 (List.replicate 32 0#8) rest48 (by simp)]
      rw [hSplit2]
      dsimp only [Nat.add_zero]
      generalize ((nestedMpl.ρ "__malloc_context") ↦ₛ pre848) = pPre,
        (((nestedMpl.ρ "__malloc_context") + 848#64) ↦ₛ List.replicate 32 0#8) = pUnm,
        (((nestedMpl.ρ "__malloc_context") + 880#64) ↦ₛ rest48) = pRest,
        (((nestedMpl.ρ "__libc") + 3#64) ↦₈ 0#8) = pLb
      ac_rfl
    rw [hCtxRejoin]
    have hOpsZero := ctxBytes_ops cZero hAct hUse (by simp [cZero]) hBnc hPad
    have hZeroLen : cZero.toBytes.length = 928 :=
      ctxBytes_length cZero hAct hUse (by simp [cZero]) hBnc hPad
    have hWrite1 : ByteSlice.write8 cZero.toBytes 912 1#8 =
        ({ c with unmapSeq := List.replicate 32 0#8, seq := 1#8 }).toBytes := hOpsZero.2.2.2.2.2 1#8
    generalize hZeroBs : cZero.toBytes = zeroBs at hZeroLen hWrite1 ⊢
    wp_step
    wp_str8_perm mS hmS
    wp_step
    apply SepWP.done
    · simp only [arm64_norm]; try bv_lin
    · exact hrunL
    · refine ⟨⟨by simpa using hspL, hbrkL, hmS.trans hpermL, hphysL,
        by dsimp only [MallocngProcPreserved] at hProcL ⊢; simp [arm64_norm, hProcL],
        untouchedCS_step hcsL (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
        by simp [hx19L], by simp [hx20L], by simp [hx24L], by simp [hx25L]⟩, ?_⟩
      simpa [hWrite1] using Entails.refl _
  · have hSeqNe : c.seq ≠ 0xff#8 := by
      intro hEq; rw [hEq] at hSeqFF; simp at hSeqFF
    dsimp only [c']
    rw [ite_eq_right hSeqNe]
    wp_step
    wp_str8_perm mS hmS
    apply SepWP.done
    · simp only [arm64_norm]; try bv_lin
    · exact hrun
    · refine ⟨⟨by simpa using hsp, rfl, hmS, rfl,
        by dsimp only [MallocngProcPreserved] at hProc ⊢; simp [arm64_norm, hProc],
        untouchedCS_step hcs (by simp [arm64_norm]) (by simp [arm64_norm]) (by simp [arm64_norm]) (by simp [calleeSavedVRegs]),
        by simp [arm64_norm], by simpa [arm64_norm] using hx20, by simp [arm64_norm], by simp [arm64_norm]⟩, ?_⟩
      have hVal : BitVec.truncate 8 (BitVec.zeroExtend 32 c.seq + 1#32) = c.seq + 1#8 := hAdd1 c.seq
      simpa [hGetSeqOpt, hVal, hWriteInc] using Entails.refl _


end CaseStudies.AlloyRlp.Proofs
