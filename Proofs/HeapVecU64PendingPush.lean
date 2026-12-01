module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorGrowCall
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowPush

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``heapPC11 then some (.const ``heapPurePC11 us)
      else if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if n.getPrefix == ns && n.getString!.startsWith "heapPC11_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple
          (n.getString!.replace "heapPC11_" "heapPurePC11_")) us)
      else none
    | _ => none
  let .thmInfo ci ← getConstInfo ``heapVecU64_grow_push | throwError "expected checked proof"
  liftTermElabM do
    addDecl (.thmDecl {
      name := ns ++ `heapVecU64_pure_grow_push
      levelParams := ci.levelParams
      type := translate ci.type
      value := translate ci.value })

/-- Store the pending word after actual growth, extending the initialized
prefix by its exact eight little-endian bytes. Spare bytes, the block token
and the allocator's post-environment survive the store and loop branch. -/
theorem heapVecU64_pending_push [RlpHeapPlaced] (J : MallocngIface) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (origin s0 : State)
    (value cursor data tp brkStart : BitVec 64)
    (capacity length remaining : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hbytes : bs.length = 8 * length) (hroom : length < capacity)
    (hcap : 8 * capacity < 2^64)
    (hb : remaining < 2^64)
    (hpc : s0.pc = heapPl11.base + 664#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx25 : s0.readReg64 .x25 = value) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none))
      (heapPl11.base + (if remaining = 0 then 692#64 else 420#64)) s0
      (heapU64LoopLocals s0.sp cursor data capacity length remaining ∗
        (MallocngInitBlock J γ).interp data (8 * capacity, bs) ∗
        MallocngPostEnv J γ A tp brkStart b ivs origin s0)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (length + 1) ∧
        heapU64ItemStable ((s0.writeReg64 .x24 data).writeReg64 .x1
          (s0.readReg64 .x23)) sf ∧ ProofLib.NonSyscallPreserved s0 sf ∧
        (Q ⊢ heapU64LoopLocals s0.sp cursor data capacity (length + 1) remaining ∗
          (MallocngInitBlock J γ).interp data (8 * capacity, bs ++ unpack64 value) ∗
          MallocngPostEnv J γ A tp brkStart b ivs origin sf)) := by
  have hpush := SepWP.lift_noSyscalls
    (prog := heapPC11.rebase heapPl11.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapVecU64_pure_grow_push s0 cursor data value capacity length remaining hb
      hpc hrun hsp hx22 hx25)
  have hpush' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (length + 1) ∧
        heapU64ItemStable ((s0.writeReg64 .x24 data).writeReg64 .x1
          (s0.readReg64 .x23)) sf)
        (heapU64LoopLocals s0.sp cursor data capacity (length + 1) remaining ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ value))) :=
    SepWP.mono hpush (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  have hsplit : 8 * capacity - bs.length = 8 + (8 * capacity - (bs.length + 8)) := by omega
  have haddr : data + BitVec.ofNat 64 bs.length + 8#64 =
      data + BitVec.ofNat 64 (bs.length + 8) := by bv_arith
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hpush'
    (F := J.Block γ data (8 * capacity) ∗ pointsToBytes data bs ∗
      memRegion (data + BitVec.ofNat 64 (bs.length + 8)) (8 * capacity - (bs.length + 8)) ∗
      MallocngPostEnv J γ A tp brkStart b ivs origin s0))) ?_
  · dsimp only [MallocngInitBlock]
    rw [hsplit, memRegion_split (data + BitVec.ofNat 64 bs.length) 8
      (8 * capacity - (bs.length + 8)) (by omega), haddr, hbytes]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvm, h8f, h22f, hstable⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      rcases hstable with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp⟩
      simpa [MallocngProcPreserved] using hp
    refine ⟨h8f, h22f, hstable, hvm, ?_⟩
    have he := heapVecU8_postEnv_resume J γ A tp brkStart b ivs origin s0 sf hproc
      hvm.2.2.1 hvm.2.1
    apply Entails.trans hR
    dsimp only [MallocngInitBlock]
    rw [pointsToBytes_append]
    simp only [List.length_append, unpack64_length]
    rw [← pointsTo64_eq_pointsToBytes]
    have hframe := sepConj_mono_right
      (P := heapU64LoopLocals s0.sp cursor data capacity (length + 1) remaining ∗
        J.Block γ data (8 * capacity) ∗ pointsToBytes data bs ∗
        ((data + BitVec.ofNat 64 bs.length) ↦₆₄ value) ∗
        memRegion (data + BitVec.ofNat 64 (bs.length + 8))
          (8 * capacity - (bs.length + 8))) he
    refine Entails.trans ?_ (Entails.trans hframe ?_)
    all_goals rw [hbytes]; sep_entail

end CaseStudies.AlloyRlp.Proofs
