module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocLargeMeta

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm] theorem raw_malloc_add_588_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC27.rebase b X).fetch (b + 588#64) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 25#5)
        ((lo12Of (rawPl27.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 588, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x91000320#32) rawPlaceable27 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw27_code_eq raw27_tree_size rawPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib27) (pl := rawPl27)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_malloc_add_412_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC27.rebase b X).fetch (b + 412#64) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 24#5)
        ((lo12Of (rawPl27.ρ "__malloc_lock")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 412, kind := .addLo12, sym := "__malloc_lock"})
    (w := 0x91000300#32) rawPlaceable27 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw27_code_eq raw27_tree_size rawPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib27) (pl := rawPl27)
      (sym := "__malloc_lock") rfl (by rfl_kernel) rfl) rfl rfl

/-- Caller frame pointer, untouched registers/SIMD and physical budget
through actual large group descriptor/context stores. -/
def RawMallocGroupPreserved (s0 sf : State) : Prop :=
  MallocImplUntouchedCS s0 sf ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.physMemAvail = s0.physMemAvail

theorem raw_malloc_group_preserved_step {s0 s sf : State} (h : RawMallocGroupPreserved s0 s)
    (h26 : sf.readReg64 .x26 = s.readReg64 .x26)
    (h27 : sf.readReg64 .x27 = s.readReg64 .x27)
    (h28 : sf.readReg64 .x28 = s.readReg64 .x28)
    (hv : calleeSavedVRegs sf = calleeSavedVRegs s)
    (hfp : sf.readReg64 .fp = s.readReg64 .fp)
    (hphys : sf.physMemAvail = s.physMemAvail) : RawMallocGroupPreserved s0 sf :=
  ⟨untouchedCS_step h.1 h26 h27 h28 hv, hfp.trans h.2.1, hphys.trans h.2.2⟩

set_option maxHeartbeats 400000 in
theorem raw_malloc_large_group_stores [RlpRawPlaced]
    {s0 s : State} {F : SepProp} {m mb : BitVec 64} {req len : Nat}
    {c : CtxFields} {oom : State → SepProp}
    (hAct : c.active.length = 48) (hUse : c.usageByClass.length = 48)
    (hUnm : c.unmapSeq.length = 32) (hBnc : c.bounces.length = 32)
    (hPad : c.seqPad.length = 7)
    (hLenLo : 4096 ≤ len)
    (hmNe0 : m ≠ 0#64)
    (hPkEq : (((BitVec.ofNat 64 req + 0x1013#64) &&& 0xfffffffffffff000#64) ||| 0xfe0#64) =
      (mkLargeGroup m mb len).packedWord)
    (hpc : s.pc = rawPl27.base + 580#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp)
    (hProc : MallocngProcPreserved s0 s) (hcs : RawMallocGroupPreserved s0 s)
    (hx0 : s.readReg64 (.gpr 0#5) = m)
    (hx19 : s.readReg64 (.gpr 19#5) = mb)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx24 : s.readReg64 (.gpr 24#5) = pageOf (rawPl27.ρ "__malloc_lock"))
    (hx25 : s.readReg64 (.gpr 25#5) = pageOf (rawPl27.ρ "__malloc_context")) :
    let gNew := mkLargeGroup m mb len
    let groupBytes := unpack64 m ++ List.replicate (len - 8) 0#8
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 416#64) s
      ((m ↦ₛ List.replicate 40 0#8) ∗ (mb ↦ₛ List.replicate len 0#8) ∗
       ((rawPl27.ρ "__malloc_context") ↦ₛ c.toBytes) ∗ F)
      (fun s1 P1 =>
        (s1.sp = s0.sp ∧ s1.brk = s.brk ∧ s1.mem.perm = s.mem.perm ∧
         MallocngProcPreserved s0 s1 ∧ RawMallocGroupPreserved s0 s1 ∧
         s1.readReg64 (.gpr 0#5) = (rawPl27.ρ "__malloc_lock") ∧
         s1.readReg64 (.gpr 19#5) = BitVec.zeroExtend 64 (c.mmapCounter + 1#32) ∧
         s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
         s1.readReg64 (.gpr 21#5) = 0#64 ∧
         s1.readReg64 (.gpr 22#5) = m ∧
         s1.readReg64 (.gpr 23#5) = 0#64) ∧
        (P1 ⊢ (m ↦ₛ gNew.metaBytes) ∗ (mb ↦ₛ groupBytes) ∗
          ((rawPl27.ρ "__malloc_context") ↦ₛ ({ c with mmapCounter := c.mmapCounter + 1#32 }).toBytes) ∗ F))
      oom := by
  intro gNew groupBytes
  have hf588 := raw_malloc_add_588_fetch rawPl27.base (fun _ => none)
  have hf412 := raw_malloc_add_412_fetch rawPl27.base (fun _ => none)
  obtain ⟨hm1Len, hm2Len, hm3Len, hm4Eq, hMbWrite⟩ := large_meta_mem_writes m mb len (by omega)
  have hCtxOps := ctxBytes_ops c hAct hUse hUnm hBnc hPad
  have hCtxLen : c.toBytes.length = 928 := raw_malloc_ctxBytes_length c hAct hUse hUnm hBnc hPad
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
      hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))),
      by dsimp only [MallocngProcPreserved] at hProc ⊢; simp [arm64_norm, hProc],
      raw_malloc_group_preserved_step hcs (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
      by simp, by simp [hGetMmc], by simp [hx20], by simp,
      by simp, by simp⟩, ?_⟩
    simpa [hx0, hx19, hx20, hPkEq, hGetMmc, hm4Eq, hMbWrite, hCtxWrite, gNew, groupBytes]
      using Entails.refl _


end CaseStudies.AlloyRlp.Proofs.Raw
