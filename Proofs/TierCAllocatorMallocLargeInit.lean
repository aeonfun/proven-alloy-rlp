/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocLargeSeqCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev tierCLargeInitMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCLargeInit 27 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 278 rebase rho sub
  [412 → 412, 580 → 648]

@[simp, arm64_norm, wp_norm] theorem tierCLargeInit_context [RlpTierCHeapPlaced] :
    tierCLargeInitPl27.ρ "__malloc_context" = nestedMpl.ρ "__malloc_context" := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCLargeInitPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem tierCLargeInit_lock [RlpTierCHeapPlaced] :
    tierCLargeInitPl27.ρ "__malloc_lock" = nestedMpl.ρ "__malloc_lock" := by
  have hl : lookupBlockSym "__malloc_lock" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCLargeInitPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm] theorem tierCLargeInitPC27_rebase_fetch_0x24c [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCLargeInitPC27.rebase b X).fetch (b + 588#64) =
      some (.addSubImm .W64 .ADD .x0 .x25
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000320#32) (r :=
    { off := 588, kind := .addLo12, sym := "__malloc_context" }) tierCLargeInitPlaceable27
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCLargeInit27_code_eq tierCLargeInit27_tree_size tierCLargeInitPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCLargeInit_context] using
      (blk_target_ext_zero (lib := tierCLargeInitLib27) (pl := tierCLargeInitPl27)
        (r := { off := 588, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCLargeInitPC27_rebase_fetch_0x19c [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCLargeInitPC27.rebase b X).fetch (b + 412#64) =
      some (.addSubImm .W64 .ADD .x0 .x24
        ((lo12Of (nestedMpl.ρ "__malloc_lock")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000300#32) (r :=
    { off := 412, kind := .addLo12, sym := "__malloc_lock" }) tierCLargeInitPlaceable27
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCLargeInit27_code_eq tierCLargeInit27_tree_size tierCLargeInitPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCLargeInit_lock] using
      (blk_target_ext_zero (lib := tierCLargeInitLib27) (pl := tierCLargeInitPl27)
        (r := { off := 412, kind := .addLo12, sym := "__malloc_lock" })
        (sym := "__malloc_lock") rfl (by rfl_kernel) rfl)) rfl rfl

private theorem ctxBytes_length (c : CtxFields)
    (hAct : c.active.length = 48) (hUse : c.usageByClass.length = 48)
    (hUnm : c.unmapSeq.length = 32) (hBnc : c.bounces.length = 32) (hPad : c.seqPad.length = 7) :
    c.toBytes.length = 928 := by
  obtain ⟨hPre, hSuf, hEq, _⟩ := ctxBytes_seq_split hAct hUse hUnm hBnc hPad
  have h := congrArg List.length hEq
  simp only [List.length_append, List.length_singleton] at hPre hSuf h
  omega

set_option maxHeartbeats 400000 in
/-- Actual large-group header, user-region backlink and mmap-counter stores
through the common allocator join. Every store preserves physical reserve
and permissions; no allocator premise is used. -/
theorem tierCAllocatorVm_malloc_large_init [RlpTierCHeapPlaced]
    {s0 s : State} {F : SepProp} {m mb : BitVec 64} {req len : Nat}
    {c : CtxFields} {oom : State → SepProp}
    (hAct : c.active.length = 48) (hUse : c.usageByClass.length = 48)
    (hUnm : c.unmapSeq.length = 32) (hBnc : c.bounces.length = 32)
    (hPad : c.seqPad.length = 7)
    (hLenLo : 4096 ≤ len)
    (hmNe0 : m ≠ 0#64)
    (hPkEq : (((BitVec.ofNat 64 req + 0x1013#64) &&& 0xfffffffffffff000#64) ||| 0xfe0#64) =
      (mkLargeGroup m mb len).packedWord)
    (hpc : s.pc = tierCLargeInitPl27.base + 580#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp)
    (hProc : MallocngProcPreserved s0 s) (hcs : MallocImplUntouchedCS s0 s)
    (hx0 : s.readReg64 (.gpr 0#5) = m)
    (hx19 : s.readReg64 (.gpr 19#5) = mb)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx24 : s.readReg64 (.gpr 24#5) = pageOf (nestedMpl.ρ "__malloc_lock"))
    (hx25 : s.readReg64 (.gpr 25#5) = pageOf (nestedMpl.ρ "__malloc_context")) :
    let gNew := mkLargeGroup m mb len
    let groupBytes := unpack64 m ++ List.replicate (len - 8) 0#8
    SepWP (tierCLargeInitPC27.rebase tierCLargeInitPl27.base (fun _ => none)) (tierCLargeInitPl27.base + 416#64) s
      ((m ↦ₛ List.replicate 40 0#8) ∗ (mb ↦ₛ List.replicate len 0#8) ∗
       ((nestedMpl.ρ "__malloc_context") ↦ₛ c.toBytes) ∗ F)
      (fun s1 P1 =>
        (s1.sp = s0.sp ∧ s1.brk = s.brk ∧ s1.mem.perm = s.mem.perm ∧ s1.physMemAvail = s.physMemAvail ∧
         MallocngProcPreserved s0 s1 ∧ MallocImplUntouchedCS s0 s1 ∧
         s1.readReg64 (.gpr 0#5) = (nestedMpl.ρ "__malloc_lock") ∧
         s1.readReg64 (.gpr 19#5) = BitVec.zeroExtend 64 (c.mmapCounter + 1#32) ∧
         s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
         s1.readReg64 (.gpr 21#5) = 0#64 ∧
         s1.readReg64 (.gpr 22#5) = m ∧
         s1.readReg64 (.gpr 23#5) = 0#64) ∧
        (P1 ⊢ (m ↦ₛ gNew.metaBytes) ∗ (mb ↦ₛ groupBytes) ∗
          ((nestedMpl.ρ "__malloc_context") ↦ₛ ({ c with mmapCounter := c.mmapCounter + 1#32 }).toBytes) ∗ F))
      oom := by
  intro gNew groupBytes
  obtain ⟨hm1Len, hm2Len, hm3Len, hm4Eq, hMbWrite⟩ := large_meta_mem_writes m mb len (by omega)
  have hCtxOps := ctxBytes_ops c hAct hUse hUnm hBnc hPad
  have hCtxLen : c.toBytes.length = 928 := ctxBytes_length c hAct hUse hUnm hBnc hPad
  have hGetMmc :
      pack32 (c.toBytes[12]?.getD 0#8) (c.toBytes[13]?.getD 0#8)
        (c.toBytes[14]?.getD 0#8) (c.toBytes[15]?.getD 0#8) = c.mmapCounter := by
    simpa only [List.getD_eq_getElem?_getD] using hCtxOps.1
  have hCtxWrite : ByteSlice.write32 c.toBytes 12 (c.mmapCounter + 1#32) =
      ({ c with mmapCounter := c.mmapCounter + 1#32 }).toBytes := hCtxOps.2.1 (c.mmapCounter + 1#32)
  generalize hCtxBs : c.toBytes = ctxBs at hCtxLen hGetMmc hCtxWrite ⊢
  generalize hm0 : List.replicate 40 0#8 = m0Bs at hm1Len hm2Len hm3Len hm4Eq ⊢
  have hm0Len : m0Bs.length = 40 := by subst hm0; rfl
  generalize hmb0 : List.replicate len 0#8 = mb0Bs at hMbWrite ⊢
  have hmb0Len : mb0Bs.length = len := by subst hmb0; simp
  wp_steps 2
  wp_if hCbz
  · exact False.elim (hmNe0 (by simpa [hx0] using hCbz))
  wp_step
  wp_str64_perm mm1 hmm1
  wp_str64_perm mm2 hmm2
  wp_steps 2
  wp_str32_perm mm3 hmm3
  wp_steps 6
  wp_str32_perm mm4 hmm4
  wp_str32_perm mm5 hmm5
  wp_str64_perm mm6 hmm6
  wp_steps 2
  apply SepWP.done
  · simp only [arm64_norm]; try bv_lin
  · exact hrun
  · refine ⟨⟨by simpa using hsp, rfl,
      hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))), rfl,
      by dsimp only [MallocngProcPreserved] at hProc ⊢; simp [arm64_norm, hProc],
      untouchedCS_step hcs (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
      by simp, by simp [hGetMmc], by simp [hx20], by simp,
      by simp, by simp⟩, ?_⟩
    simpa [hx0, hx19, hx20, hPkEq, hGetMmc, hm4Eq, hMbWrite, hCtxWrite, gNew, groupBytes]
      using Entails.refl _


end CaseStudies.AlloyRlp.Proofs
