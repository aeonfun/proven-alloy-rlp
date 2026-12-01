module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapPost
import all CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapPost
import all CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocRead
import all ProofLib.GenPlacedFetches
import all ProofLib.GenPlacedOddSites
import all VerifiedLibraries.Mallocng.Proofs.PlacedFetchBase
import ProofLib.TrustedClosure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCPureReallocMremap
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open CaseStudies.AlloyRlp.Proofs.TierCRealloc
open CaseStudies.AlloyRlp.Proofs.TierCReallocMremap
arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

def purePC [RlpTierCHeapPlaced] : Program := TierCRealloc.tierCReallocPC31.withSvc noSyscalls

/- Kernel-recheck the post-mremap instruction proof with no syscall escape,
then use the unchanged standard lifter to expose exact physical preservation. -/
open Lean Meta Elab Command ProofLib.TrustedClosure in
run_cmd do
  let env ← getEnv
  let modules := #[`CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapPost]
  let eligible := fun n => modules.contains (definingModuleOf env n) ||
    ((env.find? n).any fun ci =>
      ci.type.getUsedConstants.contains ``Syscall.standard ||
      ci.type.getUsedConstants.contains ``TierCRealloc.tierCReallocPC31)
  let root := `CaseStudies.AlloyRlp.Proofs.TierCReallocMremap.realloc_s3_post_mremap_ok
  let mut worklist := #[(root, false)]
  let mut seen : Std.HashSet Name := {}
  let mut mapping : Std.HashMap Name Name := {}
  while !worklist.isEmpty do
    let (n, expanded) := worklist.back!
    worklist := worklist.pop
    if seen.contains n then continue
    if n.getString!.startsWith "tierCReallocPC31_rebase_fetch_" then
      let target := `CaseStudies.AlloyRlp.Proofs.TierCPureReallocMremap.Fetch ++ n
      liftTermElabM do
        let ci ← getConstInfo n
        forallTelescope ci.type fun xs ty => do
          let some (_, lhs, _) := ty.eq? | throwError "expected fetch equality"
          let hsvc ← mkAppM ``ProofLib.fetch_withSvc #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
          let proof ← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst n) xs]
          let value ← mkLambdaFVars xs proof
          addDecl (.thmDecl {
            name := target
            levelParams := ci.levelParams
            type := ← inferType value
            value })
      mapping := mapping.insert n target
      seen := seen.insert n
      continue
    let ci ← getConstInfo n
    let value ← match ci with
      | .thmInfo ci => pure ci.value
      | .defnInfo ci => pure ci.value
      | _ => throwError "unexpected replay declaration {n}"
    if !expanded then
      worklist := worklist.push (n, true)
      let deps := (ci.type.getUsedConstants ++ value.getUsedConstants).toList
      for d in deps do
        if eligible d && d != ``TierCRealloc.tierCReallocPC31 && !seen.contains d then
          worklist := worklist.push (d, false)
    else
      let translate := fun e => e.replace fun
        | .const d us =>
          if d == ``TierCRealloc.tierCReallocPC31 then some (.const ``purePC us)
          else if d == ``Syscall.standard then some (.const ``noSyscalls us)
          else mapping[d]?.map (fun d' => .const d' us)
        | _ => none
      let ty := translate ci.type
      let val := translate value
      if ty != ci.type || val != value then
        let name := `CaseStudies.AlloyRlp.Proofs.TierCPureReallocMremap.Rechecked ++ n
        liftTermElabM do
          match ci with
          | .thmInfo ci => addDecl (.thmDecl {
              name, levelParams := ci.levelParams, type := ty, value := val })
          | .defnInfo ci => addDecl (.defnDecl {
              name, levelParams := ci.levelParams, type := ty, value := val,
              hints := ci.hints, safety := ci.safety })
          | _ => throwError "unexpected replay declaration {n}"
        mapping := mapping.insert n name
      seen := seen.insert n


theorem realloc_s3_post_mremap_physical [RlpTierCHeapPlaced] {b : BitVec 64} (hb : b = tierCReallocPl31.base)
    (γ : GhostName) (tp brkStart : BitVec 64) (bgt : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (s0 s : State) (st : MallocngSt)
    (hCount : MallocngCountIvsWF bgt ivs0 st)
    (hwf : MallocngWF tierCEnframeStoreAddrs.base brkStart s0.brk bgt.liveCost bgt.peakCost st)
    {g : GroupDesc} (hg : g ∈ st.groups) (hIdx0 : 0 < g.slots.length)
    {p : BitVec 64} {oldSz oldEff al : Nat} (origBs tailBs : List (BitVec 8))
    (hOrigLe : origBs.length ≤ oldSz) (hTailLen : tailBs.length = oldSz - origBs.length)
    (hSlot0 : g.slots[0]'hIdx0 = .liveUser p oldSz oldEff)
    (hSc63 : g.sc = 63)
    {newBase : BitVec 64} {needed newSz : Nat}
    (errnoVal : BitVec 32)
    {Frame : SepProp}
    (hNewLo : 131051 < newSz) (hNewHi : newSz ≤ MallocngMaxAllocSize)
    (hNeedEq : needed = ((newSz + (p.toNat - (g.slotStart 0).toNat) + 4115) / 4096) * 4096)
    (hNewBaseGe : 4096 ≤ newBase.toNat) (hNewBaseAl : newBase.toNat % 4096 = 0)
    (hNewBaseFit : newBase.toNat + needed ≤ 2 ^ 48)
    (hOldRw : ∀ x, InRegion g.mem (g.maplen * 4096) x → s0.mem.perm x = some Perm.rw)
    (hPermRel :
      (newBase = g.mem ∧ needed = g.maplen * 4096 ∧ s.mem.perm = s0.mem.perm) ∨
      (∃ m1 : Memory, m1.perm = s0.mem.perm ∧
        s.mem.perm = (m1.remapRw g.mem (g.maplen * 4096) newBase needed).perm))
    (hpc : s.pc = b + 0x364#64) (hrun : s.status = .Running)
    (hbrk : s.brk = s0.brk) (hproc : MallocngProcPreserved s0 s)
    (htp0 : s0.tpidrEl0 = tp) (hbrks0 : s0.brkStart = brkStart)
    (hsp : s.sp = s0.sp - 80#64) (hal : s.spAligned = true) (hsp0 : s0.sp &&& 15#64 = 0#64)
    (hx0 : s.readReg64 .x0 = newBase)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 (p.toNat - (g.slotStart 0).toNat))
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 newSz)
    (hx22 : s.readReg64 .x22 = g.metaPtr)
    (hx24 : s.readReg64 .x24 = 0#64)
    (hx25 : s.readReg64 .x25 = BitVec.ofNat 64 (newSz + (p.toNat - (g.slotStart 0).toNat) + 4115))
    (hx26 : s.readReg64 .x26 = BitVec.ofNat 64 needed)
    (hcs : TierCRealloc.ReallocUntouchedCS s0 s) :
    let sp1 := s0.sp - 80#64
    let bf := mallocngReallocBudget true (some (oldSz, origBs)) newSz bgt
    let keptBs := origBs.take newSz
    let bsRemap0 := (mkSc63OldMapBs st.byteVal g p oldSz (origBs ++ tailBs)).take needed ++
      List.replicate (needed - g.maplen * 4096) 0#8
    SepWP (tierCReallocPC31.rebase b (fun _ => none)) (s0.readReg64 .x30) s
      ((g.metaPtr ↦ₛ g.metaBytes) ∗ (newBase ↦ₛ bsRemap0) ∗
       (TierCRealloc.ReallocSavedLo s0 sp1 ∗ TierCRealloc.ReallocSavedHi s0 sp1 ∗ stackFrameAt sp1 720 ∗
        MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ memMapped newBase needed ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ ReallocMremapFrame tierCEnframeStoreAddrs tp st g ∗
        MallocngLiveAuth γ st.liveMap ∗ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗
        (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
        ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
        ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
        MallocngTightBlock γ p oldSz al ∗ Frame))
      (fun sf Pf => ProofLib.NonSyscallPreserved s sf ∧
        (∃ newQ : BitVec 64,
          sf.mem.perm = s.mem.perm ∧ sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧
          sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ sf.readReg64 .x0 = newQ ∧
          (Pf ⊢ stackFrame s0 800 ∗
            MallocngPostEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf ivs0 s0 sf ∗
            ⌜(MallocngTightInitBlock γ al).pureWf newQ (newSz, keptBs)⌝ ∗
            (MallocngTightInitBlock γ al).interp newQ (newSz, keptBs) ∗ Frame))) := by
  intro sp1 bf keptBs bsRemap0
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  apply Rechecked.CaseStudies.AlloyRlp.Proofs.TierCReallocMremap.realloc_s3_post_mremap_ok <;> assumption

end CaseStudies.AlloyRlp.Proofs.TierCPureReallocMremap
