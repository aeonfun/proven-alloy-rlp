module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesEncodeEntry
public import VerifiedLibraries.Musl.Proofs.MemOps
public import ProofLib.Process.OracleEq

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def heapBytesEncodeImmutableSpec {α : Type} (spec : Spec α) : Spec α :=
  { spec with post := fun x s0 sf =>
      ⌜sf.oracle = s0.oracle ∧ sf.symtab = s0.symtab⌝ ∗ spec.post x s0 sf }

/-- Recover immutable architectural fields from the actual no-syscall run.
The stock memcpy contract already provides the other process fields. -/
theorem heapBytesEncode_immutable {α : Type} {P : Program} {pc : BitVec 64}
    {spec : Spec α} (hext : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = noSyscalls)
    (h : subroutine_ok P pc spec) :
    subroutine_ok P pc (heapBytesEncodeImmutableSpec spec) := by
  refine subroutine_ok_iff.mpr ?_
  intro x R s0 hpc hrun hpre hsp
  refine reaches_outcome_iff.mpr fun hcl => ?_
  rcases reaches_outcome_iff.mp
    (subroutine_ok_iff.mp h x R s0 hpc hrun hpre hsp) hcl with ⟨sf, hsteps, hout⟩
  refine ⟨sf, hsteps, ?_⟩
  rcases hout with hn | hp | he | ho
  · rcases hn with ⟨hret, hcs, hm⟩
    have hpure : Steps ((P.withSvc Syscall.standard).withSvc noSyscalls) s0 sf := by
      have heq : (P.withSvc Syscall.standard).withSvc noSyscalls = P := by
        cases P
        simp_all [Program.withSvc]
      rw [heq]
      exact hsteps
    have hstd := (steps_lift_noSyscalls (prog := P.withSvc Syscall.standard)
      hext rfl hpure hret.2.2).1
    have hora := hstd.oracle_eq_of_standard (prog := P.withSvc Syscall.standard)
      rfl (by intro pc; exact hext pc)
    have hsym := hsteps.symtab_eq
    refine Or.inl ⟨hret, hcs, ?_⟩
    simpa only [heapBytesEncodeImmutableSpec, sepConj_assoc, satisfies_pure_sepConj]
      using And.intro (And.intro hora hsym) hm
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr ho))

theorem heapBytesEncode_memcpy_words [RlpHeapPlaced] (svc : State → State) :
    (alloyRlpHeapMultiLib.blockProgram heapMpl 41 (svc := svc)).hasWords (heapMpl.base 41)
      VerifiedLibraries.Musl.memcpySymWords := by
  have h := MultiPlacedLib.hasWords_of_checkSegment
    (lib := alloyRlpHeapMultiLib) (mpl := heapMpl) (i := 41) (fo := 0)
    (ws := VerifiedLibraries.Musl.memcpySymWords) (R := [])
    (X := fun _ => none) (svc := svc)
    (by decide) RlpHeapPlaced.placeable (by decide)
  simpa [patchRelocs, VerifiedLibraries.Musl.memcpySymWords, List.zipIdx_cons] using h.1

theorem heapBytesEncode_memcpy_any [RlpHeapPlaced] (svc : State → State) (P : Program)
    (hext : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = svc) :
    subroutine_ok P (heapMpl.base 41)
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl ProofLib.StdStartup.stdMemcpySpec) := by
  have h := VerifiedLibraries.Musl.stdMemcpy_ok_of_hasWords
    (alloyRlpHeapMultiLib.blockProgram heapMpl 41 (svc := svc)) (heapMpl.base 41)
    (by intro pc; exact PlacedLib.externAt?_program_none _ _ _)
    (heapBytesEncode_memcpy_words svc)
  have hcl := subroutine_ok_mono_entails h (spec' :=
      alloyRlpHeapMultiLib.withCodeLoaded heapMpl ProofLib.StdStartup.stdMemcpySpec)
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
  exact heapU8Svc_subroutine_of_block svc (by decide) hcl hext hsvc

theorem heapBytesEncode_memcpyRO_any [RlpHeapPlaced] (svc : State → State) (P : Program)
    (hext : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = svc) :
    subroutine_ok P (heapMpl.base 41)
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl ProofLib.StdStartup.stdMemcpyROSpec) := by
  have h := VerifiedLibraries.Musl.stdMemcpyRO_ok_of_hasWords
    (alloyRlpHeapMultiLib.blockProgram heapMpl 41 (svc := svc)) (heapMpl.base 41)
    (by intro pc; exact PlacedLib.externAt?_program_none _ _ _)
    (heapBytesEncode_memcpy_words svc)
  have hcl := subroutine_ok_mono_entails h (spec' :=
      alloyRlpHeapMultiLib.withCodeLoaded heapMpl ProofLib.StdStartup.stdMemcpyROSpec)
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
  exact heapU8Svc_subroutine_of_block svc (by decide) hcl hext hsvc

theorem heapBytesEncode_pure_memcpy [RlpHeapPlaced] :
    subroutine_ok (heapPurePC13.rebase heapPl13.base (fun _ => none)) (heapMpl.base 41)
      (heapBytesEncodeImmutableSpec
        (alloyRlpHeapMultiLib.withCodeLoaded heapMpl ProofLib.StdStartup.stdMemcpySpec)) :=
  heapBytesEncode_immutable
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    (heapBytesEncode_memcpy_any noSyscalls _
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl)

theorem heapBytesEncode_pure_memcpyRO [RlpHeapPlaced] :
    subroutine_ok (heapPurePC13.rebase heapPl13.base (fun _ => none)) (heapMpl.base 41)
      (heapBytesEncodeImmutableSpec
        (alloyRlpHeapMultiLib.withCodeLoaded heapMpl ProofLib.StdStartup.stdMemcpyROSpec)) :=
  heapBytesEncode_immutable
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    (heapBytesEncode_memcpyRO_any noSyscalls _
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl)

@[simp, arm64_norm, wp_norm] theorem heapBytesEncode_memcpy_address [RlpHeapPlaced] :
    heapPl13.ρ "memcpy" = heapMpl.base 41 := by
  have h : lookupBlockSym "memcpy" alloyRlpHeapMultiLib.blocks = some (41, 0) := by decide
  simp [heapPl13, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

theorem heapBytesEncode_pure_marker [RlpHeapPlaced] :
    subroutine_ok (heapPurePC13.rebase heapPl13.base (fun _ => none)) heapPl63.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl heapU8MarkerSpec) := by
  have h := heapVecU8_pure_alloc_marker_ok
  change subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 63 (svc := noSyscalls))
    (heapMpl.base 63) _ at h
  exact heapU8Svc_subroutine_of_block noSyscalls (by decide) h
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The real marker BL/RET and argument move reach stock musl malloc
directly, with the exact request and the actual +104 continuation address. -/
theorem heapBytesEncode_pure_to_malloc [RlpHeapPlaced] (s0 : State) (request : Nat)
    (hpc : s0.pc = heapPl13.base + 92#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 request) :
    SepWP (heapPurePC13.rebase heapPl13.base (fun _ => none)) (heapMpl.base 44) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 request ∧
        sf.readReg64 .lr = heapPl13.base + 104#64 ∧ MallocngProcPreserved s0 sf) emp) := by
  simp only [Reg.x22] at hx22
  wp_cut_codeLoaded
  wp_steps
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_marker
  wp_call heapBytesEncode_pure_marker ()
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

theorem heapBytesEncode_to_malloc [RlpHeapPlaced] (s0 : State) (request : Nat)
    (hpc : s0.pc = heapPl13.base + 92#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 request) :
    SepWP (heapPC13.rebase heapPl13.base (fun _ => none)) (heapMpl.base 44) s0 emp
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
          sf.readReg64 .x0 = BitVec.ofNat 64 request ∧
          sf.readReg64 .lr = heapPl13.base + 104#64 ∧ MallocngProcPreserved s0 sf) emp sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact heapBytesEncode_pure_to_malloc s0 request hpc hrun hsp hcl hx22

theorem heapBytesEncode_pure_prefix [RlpHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p out : BitVec 64) (hb : bytes.length < 2^59)
    (hpc : s0.pc = heapPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPurePC13.rebase heapPl13.base (fun _ => none)) (heapMpl.base 44) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 112#64) 112)
      (sepPost (fun sf => heapBytesEncodeEntryRegs s0 sf p out bytes.length
          (encodeBytes bytes).length ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (encodeBytes bytes).length ∧
        sf.readReg64 .lr = heapPl13.base + 104#64)
        (inputBytes p bytes ∗ heapBytesEncodeFrame (s0.sp - 112#64) s0)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl13.base + 92#64) hcl
  refine SepWP.bind_sepPost
    (heapBytesEncode_pure_enter s0 bytes p out hb hpc hrun hsp hx0 hx1 hx2)
    (F := emp) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  have hspm := hm.1
  have h22m := hm.2.2.2.2.2.1
  apply SepWP.done hpcm hrunm
  intro hclm
  refine SepWP.done_sepPost
    (heapBytesEncode_pure_to_malloc sm (encodeBytes bytes).length hpcm hrunm
      (by unfold State.spAligned at *; rw [hspm]; bv_arith) hclm h22m)
    (F := inputBytes p bytes ∗ heapBytesEncodeFrame (s0.sp - 112#64) s0)
    (by sep_frame) ?_ (by sep_entail)
  intro sf _ _ hf
  rcases hf with ⟨hspf, hcsf, h0f, hlrf, hprocf⟩
  refine ⟨?_, h0f, hlrf⟩
  unfold heapBytesEncodeEntryRegs CalleeSavedPreserved MallocngProcPreserved at *
  simp_all

theorem heapBytesEncode_prefix [RlpHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p out : BitVec 64) (hb : bytes.length < 2^59)
    (hpc : s0.pc = heapPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPC13.rebase heapPl13.base (fun _ => none)) (heapMpl.base 44) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 112#64) 112)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => heapBytesEncodeEntryRegs s0 sf p out bytes.length
            (encodeBytes bytes).length ∧
          sf.readReg64 .x0 = BitVec.ofNat 64 (encodeBytes bytes).length ∧
          sf.readReg64 .lr = heapPl13.base + 104#64)
          (inputBytes p bytes ∗ heapBytesEncodeFrame (s0.sp - 112#64) s0) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact heapBytesEncode_pure_prefix s0 bytes p out hb hpc hrun hsp hcl hx0 hx1 hx2

end CaseStudies.AlloyRlp.Proofs
