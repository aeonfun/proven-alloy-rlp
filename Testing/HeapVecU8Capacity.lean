module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8Capacity

namespace CaseStudies.AlloyRlp
open Arm64 Proofs

example : heapU8PushCapacity 0 0 = 8 := by decide
example : heapU8PushCapacity 7 8 = 8 := by decide
example : heapU8PushCapacity 8 8 = 16 := by decide
example : heapU8PushCapacity 16 16 = 32 := by decide

example (h : HeapContext) (n : Nat) (s : State)
    (hf : HeapResourcesFit h n s) (length capacity : Nat)
    (hlen : length ≤ capacity) (hcap : capacity ≤ 2 * length + 8)
    (hitem : length < n) :
    heapU8PushCapacity length capacity ≤ heapMaxRequest n ∧
      heapU8PushCapacity length capacity < 2^63 :=
  heapU8PushCapacity_request h n s hf length capacity hlen hcap hitem

end CaseStudies.AlloyRlp
