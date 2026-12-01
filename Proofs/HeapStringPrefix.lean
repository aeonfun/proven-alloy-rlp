module

public import CaseStudies.AlloyRlp.Proofs.HeapStringAllocated
public import CaseStudies.AlloyRlp.Proofs.HeapStringValidate

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def heapStringPrefixMemory [RlpHeapPlaced] (entry : State) (m : CallMemory)
    (bytes : List UInt8) (off size : Nat) : SepProp :=
  inputBytes m.input bytes ∗ memRegion m.output 40 ∗
    memRegion (m.sp - 8192#64) 3984 ∗ memRegion (m.sp - 4208#64) 4096 ∗
    memRegion (m.sp - 112#64) 8 ∗
    ((m.sp - 104#64) ↦₆₄ (m.input + BitVec.ofNat 64 (off + size))) ∗
    ((m.sp - 96#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - (off + size))) ∗
    ((m.sp - 88#64) ↦₆₄ (-1#64)) ∗
    ((m.sp - 80#64) ↦₆₄ (m.input + BitVec.ofNat 64 off)) ∗
    ((m.sp - 72#64) ↦₆₄ BitVec.ofNat 64 size) ∗
    heapStringSaved (m.sp - 112#64) entry ∗ heapLibraryData heapMpl

def heapStringPrefixRegs (entry sf : State) (m : CallMemory) (bytes : List UInt8) : Prop :=
  sf.sp = m.sp - 112#64 ∧ sf.readReg64 .x19 = m.output ∧
    sf.readReg64 .x20 = BitVec.ofNat 64 bytes.length ∧
    sf.readReg64 .x24 = entry.readReg64 .x24 ∧ sf.readReg64 .x25 = entry.readReg64 .x25 ∧
    sf.readReg64 .x26 = entry.readReg64 .x26 ∧ sf.readReg64 .x27 = entry.readReg64 .x27 ∧
    sf.readReg64 .x28 = entry.readReg64 .x28 ∧ calleeSavedVRegs sf = calleeSavedVRegs entry ∧
    MallocngProcPreserved entry sf

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

open Lean Meta Elab Tactic in
elab "heap_string_prefix_steps" : tactic => do
  for _ in [:30] do
    let (_, off) ← ProofLib.getGoalEntryAndCurOff none
    if off == 108 then return
    evalTactic (← `(tactic| wp_step))
  throwError "String prefix exceeded instruction bound"

/-- Actual wrapper entry and parsed-method call up to the successful Result
cutpoint. The concrete parser proofs discharge the composition argument. -/
theorem heapString_parsed_prefix [RlpHeapPlaced] (entry : State) (m : CallMemory)
    (bytes : List UInt8) (off size : Nat)
    (hv : Utf8Valid ((bytes.drop off).take size)) (hb : bytes.length < 2^64)
    (hstack : 8192 ≤ m.sp.toNat)
    (hbody : ∀ svc, let prog := (heapSvcPC6 svc).rebase heapPl6.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
        (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapDecodeStrParsedSpec heapMpl bytes off size)))
    (hpc : entry.pc = heapPl10.base) (hrun : entry.status = .Running)
    (hsp : entry.spAligned = true) (hsp0 : entry.sp = m.sp)
    (hx0 : entry.readReg64 .x0 = m.input)
    (hx1 : entry.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : entry.readReg64 .x2 = m.output)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl entry.mem) :
    SepWP (heapPC10.rebase heapPl10.base (fun _ => none)) (heapPl10.base + 108#64) entry
      (inputBytes m.input bytes ∗ memRegion m.output 40 ∗
        memRegion (m.sp - 8192#64) 8192 ∗ heapLibraryData heapMpl)
      (sepPost (fun sf => heapStringPrefixRegs entry sf m bytes)
        (heapStringPrefixMemory entry m bytes off size)) := by
  have hcall := heapDecodeStr_parsed_cross (heapPC10.rebase heapPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) bytes off size (by
      have ht := hbody (heapPC10.rebase heapPl10.base (fun _ => none)).svc
      have hf : (heapSvcPC6 (heapPC10.rebase heapPl10.base (fun _ => none)).svc).fnOff
          "<alloy_rlp::header::Header>::decode_str" = 0 := heapPC6_fnOff_0x0
      simpa only [Program.fnAddr_rebase, hf, BitVec.add_zero] using ht)
  simp only [heapDecodeStrParsedSpec] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl6.base) hcl
  wp_conv_pre =>
    rw [heapString_library_data,
      memRegion_split_sub m.sp 8192 3984 4208,
      memRegion_split_sub m.sp 4208 4096 112,
      memRegion_split_sub m.sp 112 8 104,
      memRegion_split_sub m.sp 104 8 96,
      memRegion_split_sub m.sp 96 8 88,
      memRegion_split_sub m.sp 88 8 80,
      memRegion_split_sub m.sp 80 8 72,
      memRegion_split_sub m.sp 72 8 64,
      memRegion_split_sub m.sp 64 8 56,
      memRegion_split_sub m.sp 56 8 48,
      memRegion_split_sub m.sp 48 8 40,
      memRegion_split_sub m.sp 40 8 32,
      memRegion_split_sub m.sp 32 8 24,
      memRegion_split_sub m.sp 24 8 16,
      memRegion_split_sub m.sp 16 8 8]
    simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  simp only [Reg.x0, Reg.x1, Reg.x2] at hx0 hx1 hx2
  wp_steps
  apply SepWP.done
  · simp only [arm64_norm]; bv_lin
  · wp_norm_lhs
  intro hcl_m
  have hmethod_stack : 4096 ≤ (m.sp - 112#64).toNat := by bv_omega
  wp_call hcall ({ buf := m.input, cursor := m.sp - 104#64, out := m.sp - 88#64, sp := m.sp - 112#64 } : HeapStrCallMemory)
  wp_conv_pre => simp only [hv, ite_true]
  heap_string_prefix_steps
  unfold heapStringPrefixRegs heapStringPrefixMemory heapStringSaved MallocngProcPreserved at *
  rw [heapString_library_data]
  wp_done

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let .thmInfo ci ← getConstInfo (ns ++ `heapString_parsed_prefix) | throwError "expected checked proof"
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
      name := ns ++ `heapString_pure_parsed_prefix
      levelParams := ci.levelParams
      type := translate ci.type
      value := translate ci.value })

/-- Checked no-syscall lifting preserves the caller's entire VM state up to
the allocation cutpoint, including the allocator environment's state indices. -/
theorem heapString_parsed_prefix_preserved [RlpHeapPlaced] (entry : State) (m : CallMemory)
    (bytes : List UInt8) (off size : Nat)
    (hv : Utf8Valid ((bytes.drop off).take size)) (hb : bytes.length < 2^64)
    (hstack : 8192 ≤ m.sp.toNat)
    (hbody : ∀ svc, let prog := (heapSvcPC6 svc).rebase heapPl6.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
        (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapDecodeStrParsedSpec heapMpl bytes off size)))
    (hpc : entry.pc = heapPl10.base) (hrun : entry.status = .Running)
    (hsp : entry.spAligned = true) (hsp0 : entry.sp = m.sp)
    (hx0 : entry.readReg64 .x0 = m.input)
    (hx1 : entry.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : entry.readReg64 .x2 = m.output)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl entry.mem) :
    SepWP (heapPC10.rebase heapPl10.base (fun _ => none)) (heapPl10.base + 108#64) entry
      (inputBytes m.input bytes ∗ memRegion m.output 40 ∗
        memRegion (m.sp - 8192#64) 8192 ∗ heapLibraryData heapMpl)
      (fun sf Q => ProofLib.NonSyscallPreserved entry sf ∧
        (sepPost (fun sf => heapStringPrefixRegs entry sf m bytes)
        (heapStringPrefixMemory entry m bytes off size)) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact heapString_pure_parsed_prefix entry m bytes off size hv hb hstack hbody
    hpc hrun hsp hsp0 hx0 hx1 hx2 hcl

end CaseStudies.AlloyRlp.Proofs
