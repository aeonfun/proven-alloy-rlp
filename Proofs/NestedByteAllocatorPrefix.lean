module

public import CaseStudies.AlloyRlp.Proofs.NestedByteAllocatorResume
import all CaseStudies.AlloyRlp.Proofs.NestedByteAllocRequests
import all CaseStudies.AlloyRlp.Proofs.NestedByteAllocShims
import all CaseStudies.AlloyRlp.Proofs.NestedByteFinishGrow
import all ProofLib.Placed.Multi

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def nestedBytePurePC4 [RlpTierCHeapPlaced] : Program := nestedBytePC4.withSvc noSyscalls
def nestedBytePurePC5 [RlpTierCHeapPlaced] : Program := nestedBytePC5.withSvc noSyscalls
def nestedBytePurePC40 [RlpTierCHeapPlaced] : Program := nestedBytePC40.withSvc noSyscalls

/- Reinstantiate only the already proved, nonallocating prefix of finish-grow.
The allocator entries themselves are never translated to noSyscalls. Every
declaration below is checked by the kernel before execution lifting is used. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (block, words) in [(4, 22), (5, 12), (40, 1)] do
    for suffix in #["base"] ++ (List.range words).toArray.map
        (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
      let source := ns ++ Name.mkSimple (s!"nestedBytePC{block}_rebase_fetch_" ++ suffix)
      let target := ns ++ Name.mkSimple (s!"nestedBytePurePC{block}_rebase_fetch_" ++ suffix)
      if !((← getEnv).contains source) then continue
      liftTermElabM do
        let ci ← getConstInfo source
        forallTelescope ci.type fun xs ty => do
          let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
          let hsvc ← mkAppM ``ProofLib.fetch_withSvc
            #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
          let prf ← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs]
          let value ← mkLambdaFVars xs prf
          let type ← inferType value
          addDecl (.thmDecl { name := target, levelParams := [], type, value })
  let helpers :=
    [(``MultiPlacedLib.sepWP_of_other_block, ns ++ `nestedByteSvc_other_block),
     (``MultiPlacedLib.sepWP_call_block, ns ++ `nestedByteSvc_call_block),
     (``MultiPlacedLib.subroutine_ok_of_block, ns ++ `nestedByteSvc_subroutine_of_block)]
  -- These structural rules are valid for every service. Keep them
  -- service-parametric: the existing whole-library CodeLoaded predicate uses
  -- the standard service internally even though loading depends only on code.
  for (source, target) in helpers do
    let .thmInfo ci ← getConstInfo source | throwError "{source}: expected a checked theorem"
    liftTermElabM do
      withLocalDeclD `svc (← mkArrow (mkConst ``Arm64.State) (mkConst ``Arm64.State)) fun svc => do
        let translate := fun (e : Expr) => e.replace fun
          | .const n _ =>
            if n == ``Syscall.standard || n == ``execSyscall then some svc else none
          | _ => none
        let type ← mkForallFVars #[svc] (translate ci.type)
        let value ← mkLambdaFVars #[svc] (translate ci.value)
        addDecl (.thmDecl { name := target, levelParams := ci.levelParams, type, value })
  let leaves : List Name :=
    [`nestedByte_finish_alloc_enter, `nestedByte_finish_realloc_enter,
     `nestedByte_alloc_marker_ok, `nestedByte_finish_marker_request,
     `nestedByte_malloc_shim, `nestedByte_realloc_shim,
     `nestedByte_finish_to_malloc, `nestedByte_finish_to_realloc]
  let renamed := leaves.map fun n =>
    (ns ++ n, ns ++ Name.mkSimple (n.getString!.replace "nestedByte_" "nestedByte_pure_"))
  let programs := [(``nestedBytePC4, ``nestedBytePurePC4), (``nestedBytePC5, ``nestedBytePurePC5),
    (``nestedBytePC40, ``nestedBytePurePC40), (``nestedBytePC42, ``nestedBytePurePC42)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if let some (_, target) := helpers.find? (fun p => p.1 == n) then
        some (mkApp (.const target us) (mkConst ``noSyscalls))
      else if let some (_, target) := (programs ++ renamed).find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns &&
          [4, 5, 40, 42].any (fun i => n.getString!.startsWith s!"nestedBytePC{i}_rebase_fetch_") then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedBytePC" "nestedBytePurePC")) us)
      else none
    | _ => none
  for (source, target) in renamed do
    let .thmInfo ci ← getConstInfo source | throwError "{source}: expected a checked theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

/-- The complete first-allocation prefix preserves VM state, so its
allocator environment can be reindexed at the real malloc cutpoint. -/
theorem nestedByte_finish_to_malloc_preserved [RlpTierCHeapPlaced] (s0 : State)
    (out : BitVec 64) (capacity : Nat) (hpos : 0 < capacity) (hcap : capacity < 2^63)
    (hpc : s0.pc = nestedBytePl42.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (nestedMpl.base 22) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 32#64) 32)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf =>
          sf.sp = s0.sp - 32#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
          sf.readReg64 .lr = nestedBytePl42.base + 100#64 ∧
          sf.readReg64 .x0 = BitVec.ofNat 64 capacity ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x20 = out ∧
          nestedByteGrowStable s0 sf)
          (memRegion out 24 ∗ nestedByteFinishSaved (s0.sp - 32#64) s0) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact nestedByte_pure_finish_to_malloc s0 out capacity hpos hcap hpc hrun hsp hcl hx0 hx1 hx3

/-- The nonempty-buffer prefix likewise preserves permissions, physical
memory and break before calling the real realloc entry. -/
theorem nestedByte_finish_to_realloc_preserved [RlpTierCHeapPlaced] (s0 : State)
    (out data : BitVec 64) (oldCapacity capacity : Nat)
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hpos : 0 < capacity) (hcap : capacity < 2^63)
    (hpc : s0.pc = nestedBytePl42.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = data)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (nestedMpl.base 30) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 32#64) 32)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf =>
          sf.sp = s0.sp - 32#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
          sf.readReg64 .lr = nestedBytePl42.base + 44#64 ∧
          sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = BitVec.ofNat 64 capacity ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x20 = out ∧
          nestedByteGrowStable s0 sf)
          (memRegion out 24 ∗ nestedByteFinishSaved (s0.sp - 32#64) s0) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact nestedByte_pure_finish_to_realloc s0 out data oldCapacity capacity
    hold holdb hpos hcap hpc hrun hsp hcl hx0 hx1 hx2 hx3

/-- Reindexing a pre-call environment uses actual VM preservation, not just
the callee-saved ABI or the abstract heap interface. -/
theorem nestedByte_env_prefix (J : MallocngIface) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s0 sm : State)
    (hproc : MallocngProcPreserved s0 sm) (hbrk : sm.brk = s0.brk) :
    MallocngEnv J γ A tp brkStart b ivs s0 =
      MallocngEnv J γ A tp brkStart b ivs sm := by
  simp only [MallocngEnv, hproc.2.2.1, hproc.2.2.2.1, hbrk]

/-- A pure prefix changes neither the origin of the mapping allowance nor
the process fields in an allocator's exact OOM predicate. -/
theorem nestedByte_oom_prefix {svc : State → State} {request peak : Nat}
    {s0 sm sf : State} (hproc : MallocngProcPreserved s0 sm)
    (hperm : sm.mem.perm = s0.mem.perm) :
    MallocngOomCond svc request peak sm sf ↔ MallocngOomCond svc request peak s0 sf := by
  simp only [MallocngOomCond, MallocngMappedDelta, hproc.1, hproc.2.1,
    hproc.2.2.2.2.2.2, hperm]

/-- The reviewed resource domain survives every allocation-free prefix;
neither a fresh reserve assumption nor an extra mapped-cover premise is needed. -/
theorem nestedByte_resources_prefix (h : HeapContext) (n : Nat) {s0 sm : State}
    (hvm : ProofLib.NonSyscallPreserved s0 sm) :
    HeapResourcesFit h n sm ↔ HeapResourcesFit h n s0 := by
  simp only [HeapResourcesFit, hvm.2.1, hvm.2.2.2.2.1]

end CaseStudies.AlloyRlp.Proofs
