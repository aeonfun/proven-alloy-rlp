module

public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorDecodedCleanup
public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorOuterEmpty

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Outer allocation token and spare descriptor storage. Initialized rows
and child allocations are owned separately, so every cleanup consumes them once. -/
def nestedDecodedOuter (J : MallocngIface) (γ : GhostName) (data : BitVec 64)
    (capacity count : Nat) : SepProp :=
  if capacity = 0 then emp else
    ⌜data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * capacity < 2^64⌝ ∗
      J.Block γ data (24 * capacity) ∗
      memRegion (data + BitVec.ofNat 64 (24 * count)) (24 * (capacity - count))

def nestedDecodedErrorBudget (capacity : Nat) (children : List (List UInt8 × TierCAllocation))
    (b : MallocngBudget) : MallocngBudget :=
  nestedDecodedNextFreeBudget (24 * capacity) (nestedDecodedFreeBudget children b)

/-- The complete actual cleanup dispatch handles zero accepted children,
zero outer capacity, arbitrary grown child capacities and spare outer rows.
Every path reaches the original caller with exact freed budget and no new mappings. -/
theorem nestedVec_error_cleanup_dispatch [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × TierCAllocation))
    (data out tp brkStart : BitVec 64) (capacity index : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hchildren : ∀ child ∈ children, child.2.capacity < 2^64)
    (hfit : children.length ≤ capacity) (hcap : 24 * capacity < 2^64) (hi : index < 10)
    (hpc : s0.pc = nestedPl13.base + (if children = [] then 276#64 else 508#64))
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = data)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 children.length)
    (hx21 : children ≠ [] → s0.readReg64 .x21 = data + 8#64)
    (hx19 : s0.readReg64 .x19 = out) (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 index)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedDecodedChildren J γ data children ∗ nestedDecodedOuter J γ data capacity children.length ∗
        nestedDecodeErrorSaved s0.sp entry capacity ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 (nestedDecodeErrorCode index) ∧
        sf.sp = s0.sp + 160#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 160 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := nestedDecodeErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
          MallocngPostEnv J γ A tp brkStart (nestedDecodedErrorBudget capacity children b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  by_cases hc : capacity = 0
  · subst capacity
    have he : children = [] := List.length_eq_zero_iff.mp (by omega)
    subst children
    simp only [↓reduceIte] at hpc
    simpa only [nestedDecodedChildren, nestedDecodedOuter, nestedDecodedErrorBudget,
      nestedDecodedFreeBudget, nestedDecodedNextFreeBudget, Nat.mul_zero, ↓reduceIte, emp_sepConj] using
      nestedVec_error_outer_empty_return J γ entry s0 out tp brkStart index b ivs hi
        hpc hrun hsp hx19 hx23 hx27 hx28 hv hcl
  · unfold nestedDecodedOuter
    rw [if_neg hc]
    apply SepWP.weaken_pre (P' :=
      ⌜data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * capacity < 2^64⌝ ∗
        (nestedDecodedChildren J γ data children ∗ J.Block γ data (24 * capacity) ∗
          memRegion (data + BitVec.ofNat 64 (24 * children.length)) (24 * (capacity - children.length)) ∗
          nestedDecodeErrorSaved s0.sp entry capacity ∗ memRegion out 40 ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
          MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
            (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes))
      (by sep_entail)
    apply SepWP.pure_elim
    rintro ⟨hdata, halign, hwrap⟩
    have hwf : (MallocngFreeableBlock J γ).pureWf data (24 * capacity) := by
      simp only [MallocngFreeableBlock, hdata, ↓reduceIte]
      exact ⟨halign, hwrap⟩
    have hreq : 24 * capacity ≠ 0 := by omega
    by_cases he : children = []
    · subst children
      simp only [↓reduceIte] at hpc
      have hp := nestedVec_error_outer_request_return hAlloc γ entry s0 data out tp brkStart
        capacity index b ivs (by omega) (by omega) hi hwf hdata hpc hrun hsp hx20
        hx19 hx23 hx27 hx28 hv hcl
      dsimp only at hp
      simpa only [nestedDecodedChildren, List.length_nil, Nat.mul_zero,
        BitVec.add_zero, Nat.sub_zero, emp_sepConj, nestedDecodedErrorBudget,
        nestedDecodedFreeBudget, nestedDecodedNextFreeBudget, hreq, ↓reduceIte] using
        SepWP.weaken_pre (by sep_entail) hp
    · simp only [he, ↓reduceIte] at hpc
      have hp := nestedVec_error_decoded_cleanup_return hAlloc γ entry s0 children data out tp brkStart
        capacity index b ivs he (by omega) hchildren hfit hcap hi hwf hdata hpc hrun hsp hx20
        hx24 (hx21 he) hx19 hx23 hx27 hx28 hv hcl
      dsimp only at hp
      simpa only [nestedDecodedErrorBudget, nestedDecodedNextFreeBudget, hreq, ↓reduceIte] using
        SepWP.weaken_pre (by sep_entail) hp

end CaseStudies.AlloyRlp.Proofs
