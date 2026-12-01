module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendItemErrorReturn
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedAppendLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A failed scalar returns tight16 ownership of the actual current RawVec and its complete owned
allocation, without changing the allocator budget or mappings. This includes
the zero-capacity case before the first successful element. -/
theorem tierCVecU64_append_error_owned_tight [RlpTierCHeapPlaced]
    (γ : GhostName) (entry s0 : State) (first : UInt8) (tail : List UInt8)
    (out vec p data tp brkStart : BitVec 64) (capacity used : Nat)
    (bs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (e : DecodeError) (he : decodeUInt 8 (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64) (hin : p.toNat + (first :: tail).length ≤ 2^64)
    (hsps : 64 ≤ s0.sp.toNat)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((tierCU64AppendLocals s0.sp vec p data capacity used (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp data (8 * capacity, bs)) ∗ MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes) ∗
        memRegion s0.sp 8 ∗ memRegion (s0.sp + 24#64) 24 ∗
        tierCU64AppendSaved s0.sp entry ∗ memRegion out 24)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧ sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ ∃ index : Nat, index < 8 ∧ scalarErrorCode index = e.code ∧
        (Q ⊢ memRegion s0.sp 112 ∗ (out ↦₆₄ BitVec.ofNat 64 index) ∗ memRegion (out + 8#64) 16 ∗
          inputBytes p (first :: tail) ∗
          (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 used) ∗ (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp data (8 * capacity, bs)) ∗
          memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
          stackFrameAt (s0.sp - 112#64) mallocngStackBytes ∗
          MallocngEnv mallocngIface γ A tp brkStart b ivs sf)) := by
  dsimp only
  have ht := tierCVecU64_append_item_error_return entry s0 first tail vec p data out capacity used
    e he hb hin (by omega) hpc hrun hsp hx0 hx8 hx19 hx24 hx25 hx26 hx27 hx28 hv hcl
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp data (8 * capacity, bs)) ∗
      memRegion (s0.sp - 64#64) 32 ∗ memRegion (s0.sp - 112#64) 48 ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0))) ?_
  · rw [memRegion_split (s0.sp - 64#64) 32 32 (by decide)]
    have ha : s0.sp - 64#64 + 32#64 = s0.sp - 32#64 := by bv_arith
    rw [ha]
    try dsimp only [MallocngTightInitBlock]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨Q, ⟨hvm, hspf, hcsf, hprocf, index, hi, hcode, hQ⟩, hR⟩
    refine ⟨hvm, hspf, hcsf, hprocf, index, hi, hcode, Entails.trans hR ?_⟩
    apply Entails.trans (sepConj_mono_left hQ)
    have he : MallocngEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 = MallocngEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs sf := by
      unfold MallocngEnv
      rw [hvm.2.2.1, hprocf.2.2.1, hprocf.2.2.2.1]
    refine Entails.trans ?_ (Entails.trans (sepConj_mono_right
      (P := memRegion s0.sp 112 ∗ (out ↦₆₄ BitVec.ofNat 64 index) ∗ memRegion (out + 8#64) 16 ∗
        inputBytes p (first :: tail) ∗
        (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
        ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 used) ∗ (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp data (8 * capacity, bs)) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes) (Entails.of_eq he)) (by sep_entail))
    rw [memRegion_split (s0.sp - 64#64) 32 32 (by decide)]
    have ha : s0.sp - 64#64 + 32#64 = s0.sp - 32#64 := by bv_arith
    rw [ha]
    try dsimp only [MallocngTightInitBlock]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
