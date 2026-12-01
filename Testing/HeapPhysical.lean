module

import CaseStudies.AlloyRlp.Proofs.HeapExecution

namespace CaseStudies.AlloyRlp
open Arm64 ProofLib Proofs VerifiedLibraries.Mallocng

private def cellMemory (p q : Option Perm) : Memory :=
  ⟨fun a => if a = 0#64 then some (p, 7#8)
    else if a = 1#64 then some (q, 9#8) else none⟩

private def permissions : List (Option Perm) :=
  [none, some Perm.protNone, some Perm.rw, some Perm.ro, some Perm.rx]

/-- Independently evaluate every pair of two-cell permission maps: 625 cases,
including unmapped, PROT_NONE, RW, RO and executable bytes. -/
example : (permissions.all fun p => permissions.all fun q =>
    permissions.all fun r => permissions.all fun t =>
      let initial := cellMemory p q
      let current := cellMemory r t
      current.countRw 0 2 + (heapRwDelta current initial).countRw 0 2 ==
        initial.countRw 0 2 + (heapRwDelta initial current).countRw 0 2) = true := by decide

example : (heapRwDelta (cellMemory (some Perm.rw) none)
    (cellMemory (some Perm.rw) (some Perm.rw))).countRw 0 2 = 1 := by decide
example : (heapRwDelta (cellMemory (some Perm.rw) (some Perm.rw))
    (cellMemory none (some Perm.rw))).countRw 0 2 = 0 := by decide
example : (heapRwDelta (cellMemory none (some Perm.rw))
    (cellMemory (some Perm.rw) none)).countRw 0 2 = 1 := by decide
example : (heapRwDelta (cellMemory (some Perm.protNone) (some Perm.ro))
    (cellMemory (some Perm.rw) (some Perm.rw))).countRw 0 2 = 2 := by decide
example : (heapRwDelta (cellMemory (some Perm.rw) (some Perm.rw))
    (cellMemory (some Perm.protNone) (some Perm.rx))).countRw 0 2 = 0 := by decide

/-- Reusing an initially RW address does not count it twice. -/
example : (heapRwDelta (cellMemory (some Perm.rw) none)
    ((cellMemory (some Perm.rw) none).unmapNonFrozen 0 1 |>.mapZero 0 1)).countRw 0 2 = 0 := by
  decide

/-- The counting lemma is modular; it also handles the top address and a
range that wraps through zero, without an unproved no-wrap side condition. -/
example : (heapRwDelta Memory.empty
    (Memory.empty.mapZero 18446744073709551615#64 2)).countRw
      18446744073709551614#64 4 = 2 := by decide

example : MallocngInIntervals [(0, 2), (1, 2)] 1 := by
  exact ⟨(0, 2), by simp, by decide⟩
example : ¬MallocngInIntervals [(0, 2), (1, 2)] 3 := by
  simp [MallocngInIntervals]

private def beforeUpgrade := cellMemory (some Perm.protNone) none
private def afterUpgrade := cellMemory (some Perm.rw) none

/-- A zero mapped-byte delta and a no-orphan transition do NOT imply a zero
RW-byte delta. This guards the missing permission-upgrade obligation. -/
example : MallocngMappedDelta 0 0 beforeUpgrade afterUpgrade := by
  refine ⟨[], by decide, by decide, ?_⟩
  intro a ha
  apply Or.inl
  by_cases h : a = 0#64
  · subst a; rfl
  · simp [afterUpgrade, cellMemory, Memory.perm, h] at ha

example : MallocngNoOrphanMappings [] [] beforeUpgrade afterUpgrade := by
  intro a ha hor
  rcases hor with hn | ⟨iv, hi, _⟩
  · by_cases h : a = 0#64
    · subst a; contradiction
    · simp [afterUpgrade, cellMemory, Memory.perm, h] at ha
  · nomatch hi

example : ¬HeapRwUpgrade beforeUpgrade afterUpgrade [] := by
  intro hu
  have h := hu 0 (by rfl) (by rfl)
  simp [beforeUpgrade, cellMemory, Memory.perm, MallocngInIntervals,
    Perm.protNone, Perm.rw, Perm.rwx] at h

example : ¬HeapRwCover beforeUpgrade afterUpgrade [] := by
  intro hc
  have h := hc 0 (by rfl)
  simp [beforeUpgrade, cellMemory, Memory.perm, MallocngInIntervals,
    Perm.protNone, Perm.rw, Perm.rwx] at h

example : HeapRwUpgrade beforeUpgrade afterUpgrade [(0, 1)] := by
  intro a _ hr
  apply Or.inr
  refine ⟨(0, 1), by simp, ?_⟩
  by_cases h : a = 0#64
  · subst a; decide
  · simp [afterUpgrade, cellMemory, Memory.perm, h] at hr

private def svcState (nr prot : Nat) : State :=
  (({} : State).writeReg64 .x8 (BitVec.ofNat 64 nr)).writeReg64 .x2 (BitVec.ofNat 64 prot)

example : HeapAllocSvcState (svcState 214 0) := by unfold HeapAllocSvcState; decide
example : HeapAllocSvcState (svcState 215 0) := by unfold HeapAllocSvcState; decide
example : HeapAllocSvcState (svcState 216 0) := by unfold HeapAllocSvcState; decide
example : HeapAllocSvcState (svcState 222 0) := by unfold HeapAllocSvcState; decide
example : HeapAllocSvcState (svcState 226 3) := by unfold HeapAllocSvcState; decide
example : HeapAllocSvcState (svcState 233 0) := by unfold HeapAllocSvcState; decide
example : ¬HeapAllocSvcState (svcState 226 0) := by unfold HeapAllocSvcState; decide
example : ¬HeapAllocSvcState (svcState 64 3) := by unfold HeapAllocSvcState; decide

private def mmapRequest (prot physical : Nat) : State :=
  { ((svcState 222 prot).writeReg64 .x1 1).writeReg64 .x3 34 with
    physMemAvail := physical }

/- Exercise the real handler at one byte below and exactly at its physical
frontier. A PROT_NONE mapping consumes VA but not the RW physical budget. -/
set_option maxRecDepth 1000000 in
example : (Syscall.standard (mmapRequest 3 4095)).status = .OutOfMemory := by decide
set_option maxRecDepth 1000000 in
example : (Syscall.standard (mmapRequest 3 4096)).status = .Running ∧
    (Syscall.standard (mmapRequest 3 4096)).physMemAvail = 0 := by decide
set_option maxRecDepth 1000000 in
example : (Syscall.standard (mmapRequest 0 0)).status = .Running ∧
    (Syscall.standard (mmapRequest 0 0)).physMemAvail = 0 := by decide

private def protectRequest (physical : Nat) : State :=
  { ((svcState 226 3).writeReg64 .x0 65536).writeReg64 .x1 1 with
    mem := (Memory.empty.mapZero 65536 4096).setPermNonFrozen 65536 4096 Perm.protNone
    physMemAvail := physical }

set_option maxRecDepth 1000000 in
example : (Syscall.standard (protectRequest 4095)).status = .OutOfMemory := by decide
set_option maxRecDepth 1000000 in
example : (Syscall.standard (protectRequest 4096)).status = .Running ∧
    (Syscall.standard (protectRequest 4096)).physMemAvail = 0 ∧
    (Syscall.standard (protectRequest 4096)).mem.perm 65536 = some Perm.rw := by decide

example (s : State) (ivs : List (BitVec 64 × Nat))
    (hc : ∀ a, (a - s.readReg64 .x0).toNat < pageAlignUp (s.readReg64 .x1).toNat →
      MallocngInIntervals ivs a) :
    HeapRwUpgrade s.mem (execMprotect s).mem ivs :=
  heapRwUpgrade_execMprotect s ivs hc

/-- Arbitrary placements and initial RW memory, not just the finite fixtures
above, are covered by the global counting theorem. -/
example (initial current : Memory) (ivs : List (BitVec 64 × Nat))
    (hc : HeapRwCover initial current ivs) :
    rwBytes current ≤ rwBytes initial + (ivs.map Prod.snd).sum :=
  heap_rwBytes_le_of_cover initial current ivs hc

example (initial current : Memory) :
    rwBytes current + rwBytes (heapRwDelta current initial) =
      rwBytes initial + rwBytes (heapRwDelta initial current) :=
  heap_rwBytes_balance initial current

/-- Two successive successful calls discard their transient delta covers,
while retaining any tracked dynamic PROT_NONE-to-RW promotion. -/
example (sInit s0 s1 s2 : State) (ivs0 ivs1 ivs2 : List (BitVec 64 × Nat))
    (he0 : physPlusRw s0 = physPlusRw sInit)
    (hc0 : HeapRwCover sInit.mem s0.mem ivs0)
    (hu1 : HeapRwUpgrade s0.mem s1.mem ivs0)
    (hu2 : HeapRwUpgrade s1.mem s2.mem ivs1)
    (hn1 : MallocngNoOrphanMappings ivs0 ivs1 s0.mem s1.mem)
    (hn2 : MallocngNoOrphanMappings ivs1 ivs2 s1.mem s2.mem)
    (he1 : physPlusRw s1 = physPlusRw s0)
    (he2 : physPlusRw s2 = physPlusRw s1) :
    physPlusRw s2 = physPlusRw sInit ∧ HeapRwCover sInit.mem s2.mem ivs2 := by
  have h1 := heap_physical_post sInit s0 s1 ivs0 ivs1 he0 hc0 hu1 hn1 he1
  exact heap_physical_post sInit s1 s2 ivs1 ivs2 h1.1 h1.2 hu2 hn2 he2

example (initial before after : Memory) (ivs : List (BitVec 64 × Nat))
    (hc : HeapRwCover initial before ivs)
    (hu : HeapRwUpgrade before after ivs)
    (hd : MallocngMappedDelta 16 4096 before after) :
    rwBytes after ≤ rwBytes initial + (ivs.map Prod.snd).sum + 4096 :=
  heap_rwBytes_le_of_delta initial before after ivs 16 4096 hc hu hd

/-- Conservation has no final-Running hypothesis: it applies just as well
when the real standard syscall handler reports OOM. -/
example (P : Program) (s0 sf : State)
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (he : Steps P s0 sf)
    (hp : ∀ s, Steps P s0 s →
      P.fetchMem s.mem s.pc = some (.system false 0#16) → HeapAllocSvcState s)
    (_hoom : sf.status = .OutOfMemory) :
    physPlusRw sf = physPlusRw s0 :=
  heap_physPlusRw_steps hn hs he hp

example (h : HeapContext) (n priorRequest request : Nat) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hf : HeapResourcesFit h n sInit)
    (hb : HeapBudgetPost h n priorRequest budget)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ heapMaxRequest n)
    (he : physPlusRw sf = physPlusRw sInit)
    (hrw : HeapRwCover sInit.mem s0.mem ivs)
    (hu : HeapRwUpgrade s0.mem sf.mem ivs) :
    ¬MallocngOomCond Syscall.standard request budget.peakCount s0 sf :=
  heap_oom_false_of_rwCover h n sInit s0 sf budget ivs Syscall.standard request
    budget.peakCount hf hb.2.2.2.2.2 hb.2.2.2.1 hil his hc hr hb.2.2.2.1
    VerifiedLibraries.Mallocng.Proofs.mallocngSanitizedSvc_standard he hrw hu

end CaseStudies.AlloyRlp
