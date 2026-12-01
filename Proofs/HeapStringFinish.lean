module

import all VerifiedLibraries.Musl.Proofs.MemOps

public import CaseStudies.AlloyRlp.Proofs.HeapStringCopy
public import CaseStudies.AlloyRlp.Proofs.HeapStringReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

@[simp, arm64_norm, wp_norm] theorem heapString_memcpy_address [RlpHeapPlaced] :
    heapPl10.ρ "memcpy" = heapMpl.base 41 := by
  have hl : lookupBlockSym "memcpy" alloyRlpHeapMultiLib.blocks = some (41, 0) := by decide
  simp [heapPl10, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem heapString_memcpy_pc [RlpHeapPlaced] :
    heapPl10.base + 152#64 + (heapMpl.base 41 - heapPl10.base - 152#64) = heapMpl.base 41 := by bv_lin

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The allocated branch through the real memcpy call and all wrapper stores,
frame restoration and RET. The input payload remains read-only. -/
theorem heapString_copy_return [RlpHeapPlaced] (entry s0 : State)
    (out data source : BitVec 64) (payload : List UInt8) (total consumed : Nat)
    (hc : consumed ≤ total) (hb : payload.length < 2^64) (hne : data ≠ 0#64)
    (hpc : s0.pc = heapPl10.base + 136#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 total)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 payload.length)
    (hx23 : s0.readReg64 .x23 = source)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPC10.rebase heapPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      (inputBytes source payload ∗ memRegion data payload.length ∗
        memRegion out 40 ∗ memRegion s0.sp 16 ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (total - consumed)) ∗
        memRegion (s0.sp + 24#64) 24 ∗ heapStringSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 112#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes source payload ∗ pointsToBytes data (payload.map UInt8.toBitVec) ∗
          pointsToBytes out ((heapRecord data.toNat payload.length
            ⟨payload, payload.length, consumed, 0⟩).map UInt8.toBitVec) ∗
          memRegion s0.sp 112)) := by
  have hpaylen : (payload.map UInt8.toBitVec).length = payload.length := by simp
  have hpaybound : (payload.map UInt8.toBitVec).length < 2^64 := by simpa using hb
  have hcopy := heapStringMemcpy_cross (heapPC10.rebase heapPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  simp only [heapStringMemcpySpec, VerifiedLibraries.Musl.memcpyROSymSpec] at hcopy
  apply MultiPlacedLib.seq_codeLoaded (mid := heapMpl.base 41) hcl
  simp only [Reg.x0, Reg.x19, Reg.x20, Reg.x21, Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28]
    at hx0 hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28
  unfold inputBytes
  wp_steps
  apply SepWP.done
  · simp only [arm64_norm]
  · wp_norm_lhs
  intro hcl_m
  have htyped : (CType.SliceLen (payload.map UInt8.toBitVec)).valWf (BitVec.ofNat 64 payload.length) := by
    simp [CType.SliceLen, CType.SemType.valWf, hb]
  wp_call hcopy (data, source, BitVec.ofNat 64 payload.length, payload.map UInt8.toBitVec)
  wp_conv_pre => simp only [CType.MutSlice8, CType.Bytes, CType.SemType.interp]
  wp_steps
  have hcons : BitVec.ofNat 64 total - BitVec.ofNat 64 (total - consumed) =
      BitVec.ofNat 64 consumed := by bv_omega
  unfold heapStringSaved
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide),
      memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved at *
  rw [heap_record_success]
  wp_done

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let .thmInfo ci ← getConstInfo (ns ++ `heapString_copy_return) | throwError "expected checked proof"
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``heapPC10 then some (.const ``heapPurePC10 us)
      else if n == ``Syscall.standard then some (.const ``noSyscalls us)
      else if n.getPrefix == ns && n.getString!.startsWith "heapPC10_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple
          (n.getString!.replace "heapPC10_" "heapPurePC10_")) us)
      else none
    | _ => none
  liftTermElabM do
    addDecl (.thmDecl {
      name := ns ++ `heapString_pure_copy_return
      levelParams := ci.levelParams
      type := translate ci.type
      value := translate ci.value })

/-- The complete copy/return segment also preserves VM state, as established
by lifting the checked no-syscall execution. -/
theorem heapString_copy_return_preserved [RlpHeapPlaced] (entry s0 : State)
    (out data source : BitVec 64) (payload : List UInt8) (total consumed : Nat)
    (hc : consumed ≤ total) (hb : payload.length < 2^64) (hne : data ≠ 0#64)
    (hpc : s0.pc = heapPl10.base + 136#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 total)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 payload.length)
    (hx23 : s0.readReg64 .x23 = source)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPC10.rebase heapPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      (inputBytes source payload ∗ memRegion data payload.length ∗
        memRegion out 40 ∗ memRegion s0.sp 16 ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (total - consumed)) ∗
        memRegion (s0.sp + 24#64) 24 ∗ heapStringSaved s0.sp entry)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        (sepPost (fun sf =>
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 112#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes source payload ∗ pointsToBytes data (payload.map UInt8.toBitVec) ∗
          pointsToBytes out ((heapRecord data.toNat payload.length
            ⟨payload, payload.length, consumed, 0⟩).map UInt8.toBitVec) ∗
          memRegion s0.sp 112)) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact heapString_pure_copy_return entry s0 out data source payload total consumed
    hc hb hne hpc hrun hsp hcl hx0 hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28 hv

end CaseStudies.AlloyRlp.Proofs
