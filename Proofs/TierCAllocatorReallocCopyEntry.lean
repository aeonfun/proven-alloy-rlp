module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocOop
public import CaseStudies.AlloyRlp.Proofs.TierCHeapMemcpyOwned

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem realloc_memcpy_target [RlpTierCHeapPlaced] :
    tierCReallocPl31.base + 640#64 +
      (tierCReallocPl31.ρ "memcpy" - tierCReallocPl31.base - 640#64) = nestedMpl.base 19 := by
  have hl : lookupBlockSym "memcpy" alloyRlpTierCHeapMultiLib.blocks = some (19, 0) := by decide
  have he : tierCReallocPl31.ρ "memcpy" = nestedMpl.base 19 := by
    simp [tierCReallocPl31, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]
  bv_omega

@[simp, arm64_norm, wp_norm] theorem realloc_free_target [RlpTierCHeapPlaced] :
    tierCReallocPl31.base + 648#64 +
      (tierCReallocPl31.ρ "__libc_free" - tierCReallocPl31.base - 648#64) = nestedMpl.base 24 := by
  have hl : lookupBlockSym "__libc_free" alloyRlpTierCHeapMultiLib.blocks = some (24, 0) := by decide
  have he : tierCReallocPl31.ρ "__libc_free" = nestedMpl.base 24 := by
    simp [tierCReallocPl31, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]
  bv_omega

/-- Original non-null result check, exact min(old size,new size) selection,
and BL into the stock memcpy implementation. Every heap and stack byte is
framed, and the updated destination register is retained across the call. -/
theorem realloc_copy_enter [RlpTierCHeapPlaced]
    (s0 : State) (oldData data : BitVec 64) (oldSize request : Nat)
    (hold : oldSize < 2^64) (hreq : request < 2^64) (hne : data ≠ 0#64)
    (hpc : s0.pc = tierCReallocPl31.base + 616#64) (hrun : s0.status = .Running)
    (h0 : s0.readReg64 .x0 = data) (h19 : s0.readReg64 .x19 = oldData)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 request)
    (h23 : s0.readReg64 .x23 = oldData + BitVec.ofNat 64 oldSize) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (nestedMpl.base 19) s0 emp
      (sepPost (fun sf =>
        sf.sp = s0.sp ∧ sf.spAligned = s0.spAligned ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk ∧
        MallocngProcPreserved s0 sf ∧ CalleeSavedPreserved (s0.writeReg64 .x20 data) sf ∧
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = oldData ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 (min oldSize request) ∧
        sf.readReg64 .lr = tierCReallocPl31.base + 644#64) emp) := by
  have hsub : oldData + BitVec.ofNat 64 oldSize - oldData = BitVec.ofNat 64 oldSize := by bv_arith
  simp only [Reg.x0, Reg.x19, Reg.x21, Reg.x23] at h0 h19 h21 h23
  by_cases h : oldSize ≤ request
  · have hc : (BitVec.ofNat 64 oldSize).ule (BitVec.ofNat 64 request) = true := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold, Nat.mod_eq_of_lt hreq, decide_eq_true_eq]
      exact h
    rw [Nat.min_eq_left h]
    unfold MallocngProcPreserved CalleeSavedPreserved
    wp_steps
    wp_done
  · have hc : (BitVec.ofNat 64 oldSize).ule (BitVec.ofNat 64 request) = false := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold, Nat.mod_eq_of_lt hreq, decide_eq_false_iff_not]
      exact h
    rw [Nat.min_eq_right (by omega : request ≤ oldSize)]
    unfold MallocngProcPreserved CalleeSavedPreserved
    wp_steps
    wp_done

/-- Original post-copy argument setup and BL into stock libc_free. Exact
memory and physical facts survive, with the new pointer kept in x20 for RET. -/
theorem realloc_copy_to_free [RlpTierCHeapPlaced]
    (s0 : State) (oldData : BitVec 64)
    (hpc : s0.pc = tierCReallocPl31.base + 644#64) (hrun : s0.status = .Running)
    (h19 : s0.readReg64 .x19 = oldData) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (nestedMpl.base 24) s0 emp
      (sepPost (fun sf =>
        sf.sp = s0.sp ∧ sf.spAligned = s0.spAligned ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk ∧
        MallocngProcPreserved s0 sf ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .x0 = oldData ∧ sf.readReg64 .lr = tierCReallocPl31.base + 652#64) emp) := by
  simp only [Reg.x19] at h19
  unfold MallocngProcPreserved CalleeSavedPreserved
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
