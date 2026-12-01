module

import CaseStudies.AlloyRlp.Proofs.HeapResources

namespace CaseStudies.AlloyRlp
open Arm64 ProofLib Proofs VerifiedLibraries.Mallocng

private def resourceContext (J : MallocngIface)
    (budget : MallocngBudget := mallocngZeroBudget)
    (static : List (BitVec 64 × Nat) := []) : HeapContext where
  iface := J
  γ := 0
  tp := 0
  brkStart := 0
  budget := budget
  dynamicIvs := []
  staticIvs := static

private def vaCharge (h : HeapContext) (n : Nat) : Nat :=
  0x10000 + (h.staticIvs.map Prod.snd).sum + heapMappedReserve h n +
    (h.staticIvs.length + 80 + 2 * heapPeakCount h) *
      (heapStepReserve h n + 4096) + heapStepReserve h n

example : heapMaxRequest 0 = 128 := by decide
example : heapMaxRequest 65536 = 1048704 := by decide
example (J : MallocngIface) : heapPeakCost (resourceContext J) 0 = 262144 := by rfl
example (J : MallocngIface) : heapPeakCount (resourceContext J) = 4 := by rfl
example (J : MallocngIface) : heapStepReserve (resourceContext J) 0 = 33583104 := by rfl
example (J : MallocngIface) : heapMappedReserve (resourceContext J) 0 = 79720448 := by
  dsimp only [heapMappedReserve, heapStepReserve, heapPeakCost, heapPeakCount, resourceContext]
  decide
example (J : MallocngIface) : vaCharge (resourceContext J) 0 = 3069042688 := by
  dsimp only [vaCharge, heapMappedReserve, heapStepReserve, heapPeakCost, heapPeakCount, resourceContext]
  decide

/-- The next input length after this pair crosses a page-alignment boundary. -/
example (J : MallocngIface) :
    heapStepReserve (resourceContext J) 247 = heapStepReserve (resourceContext J) 248 := by rfl
example (J : MallocngIface) :
    heapStepReserve (resourceContext J) 249 = heapStepReserve (resourceContext J) 248 + 4096 := by rfl

example (J : MallocngIface) :
    heapMappedReserve (resourceContext J) 65536 = 269537280 := by
  dsimp only [heapMappedReserve, heapStepReserve, heapPeakCost, heapPeakCount, resourceContext]
  decide
example (J : MallocngIface) : vaCharge (resourceContext J) 65536 = 3352182784 := by
  dsimp only [vaCharge, heapMappedReserve, heapStepReserve, heapPeakCost, heapPeakCount, resourceContext]
  decide

/-- Exact worst-case VA frontier for zero initial budget and no static cover:
the reviewed inequality permits equality, and the very next input fails it. -/
example (J : MallocngIface) :
    vaCharge (resourceContext J) 62382961112 = 2^48 := by
  dsimp only [vaCharge, heapMappedReserve, heapStepReserve, heapPeakCost, heapPeakCount, resourceContext]
  decide
example (J : MallocngIface) :
    vaCharge (resourceContext J) 62382961113 = 2^48 + 3072 := by
  dsimp only [vaCharge, heapMappedReserve, heapStepReserve, heapPeakCost, heapPeakCount, resourceContext]
  decide
example :
    heapMaxRequest 62382961112 ≤ MallocngMaxAllocSize := by decide

/-- Nonzero caller allocations, larger historical peaks, and ten static
intervals are all charged, rather than resetting to an empty heap. -/
example (J : MallocngIface) :
    let h := resourceContext J ⟨1048576, 3145728, 5, 7⟩
      ((0, 1048576) :: List.replicate 9 (0, 0))
    heapPeakCount h = 9 ∧ heapPeakCost h 100 = 3145728 ∧
      heapStepReserve h 100 = 33603584 ∧ vaCharge h 100 = 3882500096 := by
  dsimp only [vaCharge, heapMappedReserve, heapStepReserve, heapPeakCost, heapPeakCount, resourceContext]
  decide

/-- The public realloc alignment allowance still exceeds the reviewed step
reserve on small inputs. The new VA proof does not erase this outstanding gap. -/
example (J : MallocngIface) :
    heapStepReserve (resourceContext J) 0 <
      MallocngStepBound (8 + MaxAlignedAllocAlign) 4 := by
  change 33583104 < _
  decide

/-- At the initial call all interval facts are derived from the abstract
interface and reviewed precondition, including the largest permitted request. -/
example (h : HeapContext) (facts : MallocngIfaceFacts h.iface)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (n : Nat)
    (s0 sf : State) (R : SepProp) (sz : Nat)
    (hf : HeapResourcesFit h n s0)
    (henv : s0.mem ⊨ MallocngEnv h.iface h.γ A h.tp h.brkStart
      h.budget h.dynamicIvs s0 ∗ R)
    (hd : MallocngMappedDelta 16 (heapStepReserve h n) s0.mem sf.mem)
    (hs : PAGE_SIZE ≤ sz) (ha : sz % PAGE_SIZE = 0)
    (hb : sz ≤ heapStepReserve h n) :
    MallocngHasGap sf.mem sz :=
  heap_initial_gap h facts A n s0 sf R (heapMaxRequest n) (heapPeakCount h) sz
    hf henv (Nat.le_refl _) (Nat.le_refl _) hd hs ha hb

/-- Repeated calls retain pre-existing dynamic mappings as well as newly
mapped ones. Returning to an earlier static-only cover would be unsound. -/
example (static ivs0 ivs1 ivs2 : List (BitVec 64 × Nat)) (s0 s1 s2 : State)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (static ++ ivs0) a)
    (h01 : MallocngNoOrphanMappings ivs0 ivs1 s0.mem s1.mem)
    (h12 : MallocngNoOrphanMappings ivs1 ivs2 s1.mem s2.mem) :
    ∀ a, (s2.mem.perm a).mapped = true → MallocngInIntervals (static ++ ivs2) a :=
  heap_mappedCover_post static ivs1 ivs2 s1 s2
    (heap_mappedCover_post static ivs0 ivs1 s0 s1 hc h01) h12

example (h : HeapContext) (n request : Nat) (budget : MallocngBudget)
    (hb : HeapBudgetPost h n request budget) :
    MallocngStepBound (heapMaxRequest n) budget.peakCount ≤ heapStepReserve h n :=
  heap_stepBound_le h n (heapMaxRequest n) budget.peakCount (Nat.le_refl _) hb.2.2.2.1

/-- A successful budget transition supplies both peak bounds for a subsequent
call; OOM discharge still explicitly requires the physical execution facts. -/
example (h : HeapContext) (n priorRequest request : Nat) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (svc : State → State)
    (hf : HeapResourcesFit h n sInit)
    (hbudget : HeapBudgetPost h n priorRequest budget)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ heapMaxRequest n) (hsan : MallocngSanitizedSvc svc)
    (hconserve : physPlusRw sf = physPlusRw sInit)
    (hrw : rwBytes sf.mem ≤ rwBytes sInit.mem + heapMappedReserve h n) :
    ¬MallocngOomCond svc request budget.peakCount s0 sf :=
  heap_oom_false_of_rw_bound h n sInit s0 sf budget ivs svc request budget.peakCount
    hf hbudget.2.2.2.2.2 hbudget.2.2.2.1 hil his hc hr hbudget.2.2.2.1 hsan hconserve hrw

end CaseStudies.AlloyRlp
