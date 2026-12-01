module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocPrefix
public import CaseStudies.AlloyRlp.Proofs.HeaderRawConvert

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Successful small temporary malloc reaches actual stock memcpy. -/
theorem raw_small_to_memcpy [RlpRawPlaced] (s0 : State) (data : BitVec 64)
    (hn : data ≠ 0#64) (hx0 : s0.readReg64 .x0 = data)
    (hpc : s0.pc = rawPl16.base + 940#64) (hrun : s0.status = .Running) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (rawMpl.base 19) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x0 = data ∧
        sf.readReg64 .x1 = s0.sp + 16#64 ∧ sf.readReg64 .x2 = s0.readReg64 .x21 ∧
        sf.readReg64 .x19 = data ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
        sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        sf.readReg64 .x29 = s0.readReg64 .x29 ∧ sf.readReg64 .lr = rawPl16.base + 960#64 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail) emp) := by
  iterate 5 wp_step
  unfold MallocngProcPreserved
  wp_done

/-- Restore the original ABI arguments after actual memcpy, retaining the
new temporary and the exact descriptor count. -/
theorem raw_small_after_memcpy [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl16.base + 960#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 984#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x20 ∧
        sf.readReg64 .x1 = s0.readReg64 .x24 ∧ sf.readReg64 .x2 = s0.readReg64 .x25 ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x22 ∧
        sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
        sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        sf.readReg64 .x29 = s0.readReg64 .x29 ∧ sf.readReg64 .lr = s0.readReg64 .lr ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf) emp) := by
  iterate 5 wp_step
  unfold MallocngProcPreserved
  wp_done

/-- The large-count temporary malloc initializes the actual RawVec locals
and reaches the proved second-pass head. -/
theorem raw_large_after_malloc [RlpRawPlaced] (s0 : State) (data out : BitVec 64) (capacity : Nat)
    (hn : data ≠ 0#64) (hx0 : s0.readReg64 .x0 = data)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base + 1208#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 1248#64) s0
      (((s0.sp + 8#64) ↦₆₄ out) ∗ memRegion (s0.readReg64 .x29 - 32#64) 24)
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x8 = data ∧
        sf.readReg64 .x0 = s0.readReg64 .x27 ∧ sf.readReg64 .x1 = s0.readReg64 .x26 ∧
        sf.readReg64 .x2 = out ∧ sf.readReg64 .x15 = 4294967223#64 ∧
        sf.readReg64 .x16 = 4294967287#64 ∧ sf.readReg64 .x22 = 0#64 ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧ sf.readReg64 .x29 = s0.readReg64 .x29 ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
        MallocngProcPreserved s0 sf)
        (((s0.sp + 8#64) ↦₆₄ out) ∗ rawSecondLocals (s0.readReg64 .x29) capacity 0 ∗
          ((s0.readReg64 .x29 - 24#64) ↦₆₄ data))) := by
  wp_conv_pre => rw [memRegion_split (s0.readReg64 .x29 - 32#64) 8 16 (by decide),
    memRegion_split (s0.readReg64 .x29 - 32#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  iterate 10 wp_step
  unfold rawSecondLocals MallocngProcPreserved
  wp_done

/-- Recover the pre-counted capacity and temporary after the full second pass.
The sentinel error branch is excluded by the proved request bound. -/
theorem raw_large_after_scan [RlpRawPlaced] (s0 : State) (data : BitVec 64) (capacity : Nat)
    (hb : capacity < 2^63)
    (hpc : s0.pc = rawPl16.base + 1696#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 984#64) s0
      (((s0.readReg64 .x29 - 32#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((s0.readReg64 .x29 - 24#64) ↦₆₄ data))
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x19 = data ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x1 = s0.readReg64 .x1 ∧
        sf.readReg64 .x2 = s0.readReg64 .x2 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧ sf.readReg64 .x29 = s0.readReg64 .x29 ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
        MallocngProcPreserved s0 sf)
        (((s0.readReg64 .x29 - 32#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.readReg64 .x29 - 24#64) ↦₆₄ data))) := by
  have hsentinel : BitVec.ofNat 64 capacity + 1#64 ≠ 0#64 := by bv_arith
  iterate 3 wp_step
  unfold MallocngProcPreserved
  wp_done

/-- Successful output malloc enters the actual descriptor conversion loop. -/
theorem raw_output_after_malloc [RlpRawPlaced] (s0 : State) (data : BitVec 64)
    (hn : data ≠ 0#64) (hx0 : s0.readReg64 .x0 = data)
    (hpc : s0.pc = rawPl16.base + 1596#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 1624#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x0 = data ∧
        sf.readReg64 .x1 = s0.readReg64 .x26 ∧ sf.readReg64 .x2 = s0.readReg64 .x27 ∧
        sf.readReg64 .x8 = data + 8#64 ∧ sf.readReg64 .x9 = s0.readReg64 .x19 + 8#64 ∧
        sf.readReg64 .x10 = s0.readReg64 .x22 ∧ sf.readReg64 .x20 = data ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
        sf.readReg64 .x22 = s0.readReg64 .x22 ∧ sf.readReg64 .x23 = s0.readReg64 .x23 ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧ sf.readReg64 .x29 = s0.readReg64 .x29 ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
        MallocngProcPreserved s0 sf) emp) := by
  iterate 7 wp_step
  unfold MallocngProcPreserved
  wp_done

/-- Every successful nonempty list releases its temporary through real free. -/
theorem raw_free_request [RlpRawPlaced] (s0 : State)
    (hc : s0.readReg64 .x24 ≠ 0#64)
    (hpc : s0.pc = rawPl16.base + 1652#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawMpl.base 21) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x19 ∧
        sf.readReg64 .x19 = s0.readReg64 .x2 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.readReg64 .x1 - s0.readReg64 .x23 ∧
        sf.readReg64 .x22 = s0.readReg64 .x22 ∧ sf.readReg64 .x23 = s0.readReg64 .x23 ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧ sf.readReg64 .x29 = s0.readReg64 .x29 ∧
        sf.readReg64 .lr = rawPl16.base + 1672#64 ∧ calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
        MallocngProcPreserved s0 sf) emp) := by
  have hnzExec : (s0.readReg64 .x24 == 0#64) = false := by bv_arith
  simp only [Reg.x24] at hc hnzExec
  iterate 5 wp_step
  unfold MallocngProcPreserved
  wp_done

/-- Real free returns to success record preparation. -/
theorem raw_after_free [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl16.base + 1672#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 352#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x2 = s0.readReg64 .x19 ∧
        sf.readReg64 .x8 = 0#64 ∧ sf.readReg64 .x9 = s0.readReg64 .x22 ∧
        sf.readReg64 .x10 = 0#64 ∧ sf.readReg64 .x11 = 1#64 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
        sf.readReg64 .x22 = s0.readReg64 .x22 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf) emp) := by
  iterate 6 wp_step
  unfold MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
