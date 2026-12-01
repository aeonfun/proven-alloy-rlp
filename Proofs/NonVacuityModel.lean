module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Proofs.TierCResourceMonotonicity
public import CaseStudies.AlloyRlp.Proofs.TierCU64DecodeResources
public import CaseStudies.AlloyRlp.Proofs.AllocatorPremiseChecks
public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryCodeModel
public import ProofLib.Disproof.ModelBuilder
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface

/-! Concrete memory models for the non-vacuity certificates. All finite layout
checks use kernel reduction. Ghost initialization uses the proved stock allocator
initialization rule, on the same memory that contains every extracted block. -/

@[expose] public section
namespace CaseStudies.AlloyRlp.NonVacuity
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof VerifiedLibraries VerifiedLibraries.Mallocng
open Proofs.PremiseChecks Proofs.AllocatorEntry
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

abbrev modelTp : BitVec 64 := 0x30000a4#64
abbrev modelSp : BitVec 64 := 0x2000000#64
abbrev modelBrk : BitVec 64 := 0x6000000#64
abbrev modelAuxv : BitVec 64 := 0x4000000#64
abbrev modelRand : BitVec 64 := 0x5000000#64
abbrev coverSize : Nat := 0x6001000

def modelCall : CallMemory :=
  { input := 0x3001000#64, output := 0x3002000#64, sp := modelSp }

def startupRegions (A : VerifiedLibraries.Mallocng.MallocngAddrs) : List DisproofRegion := [
  .roBytes A.sizeClasses mallocngSizeClassBytes,
  .roBytes A.debruijnFree mallocngDebruijn32Table,
  .roBytes A.medCntTab mallocngMedCntTabBytes,
  .roBytes A.smallCntTab mallocngSmallCntTabBytes,
  .roBytes A.debruijnAlloc mallocngDebruijn32Table,
  .rwBytes A.ctx (List.replicate 928 0#8),
  .rw32 A.lock 0#32,
  .rw32 A.replaced 0#32,
  .rw32 A.aaReplaced 0#32,
  .rw32 (modelTp - 0xa4#64) 0#32,
  .rw8 (A.libc + 3#64) 0#8,
  .rw64 (A.libc + 48#64) 4096#64,
  .rw64 (A.libc + 8#64) modelAuxv,
  .rw64 modelAuxv 25#64,
  .rw64 (modelAuxv + 8#64) modelRand,
  .rw64 (modelAuxv + 16#64) 0#64,
  .rw64 (modelAuxv + 24#64) 0#64,
  .rwBytes (modelRand + 8#64) (List.replicate 8 0#8) ]

theorem startupRegions_own (A : VerifiedLibraries.Mallocng.MallocngAddrs) :
    DisproofRegion.listToSepProp (startupRegions A) ⊢
      MallocngStartupResources A modelTp := by
  dsimp only [startupRegions, DisproofRegion.listToSepProp, DisproofRegion.toSepProp,
    MallocngStartupResources, MallocngRoTablesAt, MallocngRuntime]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_right modelAuxv
  apply Entails.sepExists_right 0#32
  -- Auxiliary vector: no prefix/suffix entries, one AT_RANDOM, one AT_NULL.
  have haux :
      (modelAuxv ↦₆₄ 25#64) ∗ ((modelAuxv + 8#64) ↦₆₄ modelRand) ∗
      ((modelAuxv + 16#64) ↦₆₄ 0#64) ∗ ((modelAuxv + 24#64) ↦₆₄ 0#64) ∗
      ((modelRand + 8#64) ↦ₛ List.replicate 8 0#8) ⊢ MallocngAuxvAt modelAuxv := by
    dsimp only [MallocngAuxvAt]
    apply Entails.sepExists_right ([] : List (BitVec 64 × BitVec 64))
    apply Entails.sepExists_right ([] : List (BitVec 64 × BitVec 64))
    apply Entails.sepExists_right modelRand
    apply Entails.sepExists_right 0#64
    apply Entails.sepExists_right (List.replicate 8 0#8)
    refine Entails.pure_right (by decide) ?_
    simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.append_nil, pointsToWords64_cons,
      pointsToWords64_nil, sepConj_emp]
    have hadd : modelAuxv + 8#64 + 8#64 = modelAuxv + 16#64 := by decide
    rw [hadd, show modelAuxv + 16#64 + 8#64 = modelAuxv + 24#64 by decide]
    sep_frame
  let F := MallocngRoTablesAt A ∗
    (A.ctx ↦ₛ List.replicate 928 0#8) ∗ (A.lock ↦₃₂ 0#32) ∗
    (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
    ((modelTp - 0xa4#64) ↦₃₂ 0#32) ∗ ((A.libc + 3#64) ↦₈ 0#8) ∗
    ((A.libc + 48#64) ↦₆₄ 4096#64) ∗ ((A.libc + 8#64) ↦₆₄ modelAuxv)
  refine Entails.trans (Q := F ∗ MallocngAuxvAt modelAuxv) ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_right (P := F) haux)
    dsimp only [F, MallocngRoTablesAt]
    sep_frame
  · dsimp only [F, MallocngRoTablesAt]
    sep_frame

def dataRegions (lib : MultiPlacedLib) (mpl : MultiPlacement) : List DisproofRegion :=
  (lib.data.filter fun d => !heapAllocatorSymbols.contains d.sym).map fun d =>
    if d.readOnly then .roBytes (mpl.ρ d.sym) (lib.patchedData mpl d)
    else .rwBytes (mpl.ρ d.sym) (lib.patchedData mpl d)

def libraryData (lib : MultiPlacedLib) (mpl : MultiPlacement) : SepProp :=
  sepAll ((lib.data.filter fun d => !heapAllocatorSymbols.contains d.sym).map fun d =>
    if d.readOnly then pointsToBytesRO (mpl.ρ d.sym) (lib.patchedData mpl d)
    else pointsToBytes (mpl.ρ d.sym) (lib.patchedData mpl d))

theorem regionsOwn_eq_sepAll (rs : List DisproofRegion) :
    DisproofRegion.listToSepProp rs = sepAll (rs.map DisproofRegion.toSepProp) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => rfl
    | cons t ts => simp only [DisproofRegion.listToSepProp, List.map_cons, sepAll] at ih ⊢; rw [ih]

theorem regionsOwn_append (rs ss : List DisproofRegion) :
    DisproofRegion.listToSepProp (rs ++ ss) =
      DisproofRegion.listToSepProp rs ∗ DisproofRegion.listToSepProp ss := by
  induction rs with
  | nil => simp only [List.nil_append, DisproofRegion.listToSepProp, emp_sepConj]
  | cons r rs ih =>
    cases rs with
    | nil =>
      cases ss with
      | nil => simp only [List.append_nil, DisproofRegion.listToSepProp, sepConj_emp]
      | cons s ss => rfl
    | cons t ts =>
      change r.toSepProp ∗ DisproofRegion.listToSepProp ((t :: ts) ++ ss) = _
      rw [ih]
      change r.toSepProp ∗ (DisproofRegion.listToSepProp (t :: ts) ∗ _) =
        (r.toSepProp ∗ DisproofRegion.listToSepProp (t :: ts)) ∗ _
      rw [sepConj_assoc]

theorem dataRegions_own (lib : MultiPlacedLib) (mpl : MultiPlacement) :
    DisproofRegion.listToSepProp (dataRegions lib mpl) = libraryData lib mpl := by
  rw [regionsOwn_eq_sepAll]
  unfold dataRegions libraryData
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro d hd
  dsimp only [Function.comp_def]
  split <;> rfl

def callerRegions (bytes initial : List UInt8) : List DisproofRegion :=
  [.roBytes modelCall.input (bytes.map UInt8.toBitVec),
   .rwBytes modelCall.output (initial.map UInt8.toBitVec),
   .rwRegion (modelSp - 8192#64) 8192]

def callerData (bytes initial : List UInt8) : SepProp :=
  inputBytes modelCall.input bytes ∗ pointsToBytes modelCall.output (initial.map UInt8.toBitVec) ∗
    memRegion (modelSp - 8192#64) 8192

theorem callerRegions_own (bytes initial : List UInt8) :
    DisproofRegion.listToSepProp (callerRegions bytes initial) = callerData bytes initial := rfl

def modelRegions (lib : MultiPlacedLib) (mpl : MultiPlacement) (bytes initial : List UInt8) :=
  startupRegions (heapMallocngAddrs mpl) ++ callerRegions bytes initial ++ dataRegions lib mpl

def modelPrograms (lib : MultiPlacedLib) (mpl : MultiPlacement) : List Program :=
  (List.range lib.blocks.length).map (lib.blockProgram mpl)

/-- Finite geometric obligations; no correctness or allocator assumption occurs here. -/
def ModelLayout (lib : MultiPlacedLib) (mpl : MultiPlacement) (bytes initial : List UInt8) : Prop :=
  RegionsPairwiseDisjointB ((modelRegions lib mpl bytes initial).map DisproofRegion.toSpec) = true ∧
  (modelPrograms lib mpl).all (fun p => decide
    (p.base.toNat % 4 = 0 ∧ p.base.toNat + p.code.length ≤ coverSize)) = true ∧
  (modelPrograms lib mpl).Pairwise (fun p q =>
    p.base.toNat + p.code.length ≤ q.base.toNat ∨ q.base.toNat + q.code.length ≤ p.base.toNat) ∧
  ((modelPrograms lib mpl).all fun p => ((modelRegions lib mpl bytes initial).map DisproofRegion.toSpec).all
    fun r => (MemRegionSpec.mk p.base p.code.length Perm.rx []).disjointB r) = true ∧
  ((modelRegions lib mpl bytes initial).map DisproofRegion.toSpec).all
    (fun r => decide (r.base.toNat + r.len ≤ coverSize)) = true

instance (lib : MultiPlacedLib) (mpl : MultiPlacement) (bytes initial : List UInt8) :
    Decidable (ModelLayout lib mpl bytes initial) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem region_address_bound (b a : BitVec 64) (len : Nat)
    (hb : b.toNat + len ≤ coverSize) (ha : InRegion b len a) : a.toNat < coverSize := by
  change (a - b).toNat < len at ha
  dsimp only [coverSize] at *
  bv_omega

theorem regionsMem_covered (rs : List MemRegionSpec)
    (hb : ∀ r ∈ rs, r.base.toNat + r.len ≤ coverSize)
    (a : BitVec 64) (ha : ((buildRegionsMem rs).perm a).mapped = true) : a.toNat < coverSize := by
  apply Classical.byContradiction
  intro hn
  have he : (buildRegionsMem rs).perm a = none := buildRegionsMem_perm_none rs a (by
    intro r hr hin
    exact hn (region_address_bound r.base a r.len (hb r hr) hin))
  simp [he] at ha

theorem model_memory (lib : MultiPlacedLib) (mpl : MultiPlacement) (bytes initial : List UInt8)
    (hl : ModelLayout lib mpl bytes initial) :
    ∃ m : Memory, lib.CodeLoaded mpl m ∧
      m ⊨ MallocngStartupResources (heapMallocngAddrs mpl) modelTp ∗
        (callerData bytes initial ∗ libraryData lib mpl) ∧
      ∀ a : BitVec 64, (m.perm a).mapped = true → a.toNat < coverSize := by
  obtain ⟨hdisj, hshape, hsep, hfresh, hcover⟩ := hl
  have hs : ∀ p ∈ modelPrograms lib mpl,
      p.base.toNat % 4 = 0 ∧ p.base.toNat + p.code.length ≤ 2^64 := by
    intro p hp
    have hh := of_decide_eq_true (List.all_eq_true.mp hshape p hp)
    exact ⟨hh.1, Nat.le_trans hh.2 (by decide)⟩
  have hf : ∀ p ∈ modelPrograms lib mpl, ∀ a, InRegion p.base p.code.length a →
      (buildRegionsMem ((modelRegions lib mpl bytes initial).map DisproofRegion.toSpec)).perm a = none := by
    intro p hp a ha
    apply buildRegionsMem_perm_none
    intro r hr
    have hd := (MemRegionSpec.disjointB_iff _ _).mp
      (List.all_eq_true.mp (List.all_eq_true.mp hfresh p hp) r hr)
    exact DisjointRegions.not_inRegion_right hd (by
      change p.code.length ≤ 2^64
      have := (hs p hp).2
      omega) ha
  obtain ⟨m, hloaded, hres, hout⟩ := codeImages_with_frame (modelPrograms lib mpl)
    (buildRegionsMem ((modelRegions lib mpl bytes initial).map DisproofRegion.toSpec))
    (DisproofRegion.listToSepProp (modelRegions lib mpl bytes initial)) hs hsep
    (buildRegionsMem_satisfies _ hdisj) hf
  refine ⟨m, ?_, ?_, ?_⟩
  · intro i hi
    exact hloaded _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · have he : DisproofRegion.listToSepProp (modelRegions lib mpl bytes initial) =
        DisproofRegion.listToSepProp (startupRegions (heapMallocngAddrs mpl)) ∗
        (callerData bytes initial ∗ libraryData lib mpl) := by
      simp only [modelRegions, regionsOwn_append, callerRegions_own, dataRegions_own, sepConj_assoc]
    rw [he] at hres
    exact Satisfies.mono (sepConj_mono_left (startupRegions_own _)) hres
  · intro a ha
    by_cases hin : ∃ p ∈ modelPrograms lib mpl, InRegion p.base p.code.length a
    · obtain ⟨p, hp, ha⟩ := hin
      exact region_address_bound _ _ _
        (of_decide_eq_true (List.all_eq_true.mp hshape p hp)).2 ha
    · have he := hout a (by simpa using hin)
      have hm : ((buildRegionsMem ((modelRegions lib mpl bytes initial).map DisproofRegion.toSpec)).perm a).mapped = true := by
        simpa only [Memory.perm, he] using ha
      exact regionsMem_covered _ (fun r hr => of_decide_eq_true (List.all_eq_true.mp hcover r hr)) a hm

def modelContext (γ : GhostName) : HeapContext :=
  { iface := CaseStudies.AlloyRlp.mallocngIface, γ, tp := modelTp, brkStart := modelBrk,
    budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, coverSize)] }

def modelState (m : Memory) (pc : BitVec 64) (args : List (Reg × BitVec 64)) : State :=
  { mem := m, pc, sp := modelSp, tpidrEl0 := modelTp, brkStart := modelBrk, brk := modelBrk,
    physMemAvail := 2^40,
    regs := { regs := fun i => ((args.find? (fun rv => rv.1 == .gpr i)).map Prod.snd).getD 0#64 } }

def ArgsFit (args : List (Reg × BitVec 64)) : Prop :=
  args.all (fun rv => decide ((modelState Memory.empty 0#64 args).readReg64 rv.1 = rv.2)) = true

instance (args : List (Reg × BitVec 64)) : Decidable (ArgsFit args) := inferInstanceAs (Decidable (_ = _))

theorem modelState_args (m : Memory) (pc : BitVec 64) (args : List (Reg × BitVec 64))
    (ha : ArgsFit args) : ∀ rv ∈ args, (modelState m pc args).readReg64 rv.1 = rv.2 := by
  intro rv hr
  exact of_decide_eq_true (List.all_eq_true.mp ha rv hr)

/-- A witness includes the loading and AAPCS entry premises hidden inside the
public placement-generic correctness judgment. -/
def CallWitness {α : Type} (lib : MultiPlacedLib) (mpl : MultiPlacement) (name : String)
    (spec : Spec α) (x : α) : Prop :=
  ∃ s : State, lib.Placeable mpl ∧ lib.CodeLoaded mpl s.mem ∧
    AapcsEntry s (lib.fnAddr mpl name) ∧ s.mem ⊨ spec.pre x s

theorem initialized_model (lib : MultiPlacedLib) (mpl : MultiPlacement) (bytes initial : List UInt8)
    (hl : ModelLayout lib mpl bytes initial) (pc : BitVec 64) (args : List (Reg × BitVec 64)) :
    ∃ (γ : GhostName) (m : Memory), lib.CodeLoaded mpl m ∧
      (∀ a : BitVec 64, (m.perm a).mapped = true → a.toNat < coverSize) ∧
      m ⊨ callerData bytes initial ∗ libraryData lib mpl ∗
        MallocngEnv CaseStudies.AlloyRlp.mallocngIface γ (heapMallocngAddrs mpl)
          modelTp modelBrk mallocngZeroBudget [] (modelState m pc args) := by
  obtain ⟨m, hcode, hstartup, hcover⟩ := model_memory lib mpl bytes initial hl
  have hinit := VerifiedLibraries.Mallocng.Proofs.mallocngInitResources_ok
    (heapMallocngAddrs mpl) modelTp modelBrk (by decide) (by decide)
    (by unfold MallocngBrkStartWf; decide)
  have hheap := Satisfies.of_bupd_frame_left hinit hstartup
  rw [sepExists_sepConj_left, satisfies_sepExists] at hheap
  obtain ⟨γ, hheap⟩ := hheap
  refine ⟨γ, m, hcode, hcover, ?_⟩
  rw [← Proofs.allocatorInterface_upstream] at hheap
  apply Satisfies.mono ?_ hheap
  dsimp only [MallocngEnv, modelState]
  apply Entails.trans (Q := (callerData bytes initial ∗ libraryData lib mpl) ∗
    CaseStudies.AlloyRlp.mallocngIface.MallocngHeap γ (heapMallocngAddrs mpl)
      modelTp modelBrk modelBrk mallocngZeroBudget [])
  · sep_frame
  · rw [sepConj_assoc]
    apply sepConj_mono_right
    apply sepConj_mono_right
    exact Entails.pure_right ⟨rfl, rfl⟩ (Entails.refl _)

theorem model_covered (γ : GhostName) (m : Memory)
    (hc : ∀ a : BitVec 64, (m.perm a).mapped = true → a.toNat < coverSize) :
    ∀ a : BitVec 64, (m.perm a).mapped = true →
      MallocngInIntervals ((modelContext γ).staticIvs ++ (modelContext γ).dynamicIvs) a := by
  intro a ha
  refine ⟨(0#64, coverSize), by simp [modelContext], ?_⟩
  simpa only [BitVec.sub_zero] using hc a ha

theorem model_heap_fit (γ : GhostName) (m : Memory) (pc : BitVec 64) (args : List (Reg × BitVec 64))
    (hc : ∀ a : BitVec 64, (m.perm a).mapped = true → a.toNat < coverSize)
    (n : Nat)
    (hr : heapMaxRequest n ≤ MallocngMaxAllocSize ∧
      heapMappedReserve (modelContext 0) n + heapStepReserve (modelContext 0) n ≤ 2^40 ∧
      0x10000 + coverSize + heapMappedReserve (modelContext 0) n +
        (1 + 80 + 2 * heapPeakCount (modelContext 0)) *
          (heapStepReserve (modelContext 0) n + 4096) + heapStepReserve (modelContext 0) n ≤ 2^48) :
    HeapResourcesFit (modelContext γ) n (modelState m pc args) := by
  exact ⟨hr.1, hr.2.1, model_covered γ m hc, by simp [modelContext]; decide, hr.2.2⟩

theorem model_tierC_fit (γ : GhostName) (m : Memory) (pc : BitVec 64) (args : List (Reg × BitVec 64))
    (hc : ∀ a : BitVec 64, (m.perm a).mapped = true → a.toNat < coverSize)
    (n : Nat)
    (hr : tierCMaxRequest n ≤ MallocngMaxAllocSize ∧
      tierCMappedReserve (modelContext 0) n + tierCStepReserve (modelContext 0) n ≤ 2^40 ∧
      tierCVirtualReserve (modelContext 0) n ≤ 2^48) :
    TierCHeapResourcesFit (modelContext γ) n (modelState m pc args) := by
  exact ⟨hr.1, hr.2.1, model_covered γ m hc, by simp [modelContext]; decide, hr.2.2⟩

/-- Instantiate the public theorem and obtain an actual finite execution from
one of the states that satisfies all its entry premises. -/
def CallExercised {α : Type} (lib : MultiPlacedLib) (mpl : MultiPlacement) (name : String)
    (spec : Spec α) (x : α) : Prop :=
  ∃ (s sf : State) (i off : Nat), lookupBlockSym name lib.blocks = some (i, off) ∧
    lib.Placeable mpl ∧ lib.CodeLoaded mpl s.mem ∧
    AapcsEntry s (lib.fnAddr mpl name) ∧ s.mem ⊨ spec.pre x s ∧
    Steps (lib.blockProgram mpl i) s sf ∧ SubroutineOutcome spec x emp s sf

theorem CallWitness.exercise {α : Type} {lib : MultiPlacedLib} {mpl : MultiPlacement}
    {name : String} {spec : MultiPlacement → Spec α} {x : α}
    (hw : CallWitness lib mpl name (spec mpl) x)
    (ok : lib.subroutineOk name spec) : CallExercised lib mpl name (spec mpl) x := by
  obtain ⟨s, hp, hcl, he, hpre⟩ := hw
  obtain ⟨_, i, off, hlookup, hok⟩ := ok
  have hm : s.mem ⊨ (lib.withCodeLoaded mpl (spec mpl)).pre x s ∗ emp := by
    simp only [MultiPlacedLib.withCodeLoaded, sepConj_emp]
    rw [sepConj_comm, satisfies_pure_sepConj]
    exact ⟨hcl, hpre⟩
  have hk := hok mpl hp
  simp only [subroutine_ok_iff, reaches_outcome_iff] at hk
  obtain ⟨sf, hsteps, houtcome⟩ := hk x emp s he.1 he.2.1 hm he.2.2
    (hcl i (lookupBlockSym_some hlookup).1)
  exact ⟨s, sf, i, off, hlookup, hp, hcl, he, hpre, hsteps, houtcome⟩

def HeapArithmetic (n : Nat) : Prop :=
  heapMaxRequest n ≤ MallocngMaxAllocSize ∧
  heapMappedReserve (modelContext 0) n + heapStepReserve (modelContext 0) n ≤ 2^40 ∧
  0x10000 + coverSize + heapMappedReserve (modelContext 0) n +
    (1 + 80 + 2 * heapPeakCount (modelContext 0)) *
      (heapStepReserve (modelContext 0) n + 4096) + heapStepReserve (modelContext 0) n ≤ 2^48

def TierCArithmetic (n : Nat) : Prop :=
  tierCMaxRequest n ≤ MallocngMaxAllocSize ∧
  tierCMappedReserve (modelContext 0) n + tierCStepReserve (modelContext 0) n ≤ 2^40 ∧
  tierCVirtualReserve (modelContext 0) n ≤ 2^48

instance (n : Nat) : Decidable (HeapArithmetic n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (n : Nat) : Decidable (TierCArithmetic n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem heapCallWitness (name : String) (args : CallMemory → List (Reg × BitVec 64))
    (bytes initial : List UInt8) (width : Nat) (result : HeapResult)
    (hl : ModelLayout alloyRlpHeapMultiLib allocatorHeapValidPlacement bytes initial)
    (ha : ArgsFit (args modelCall)) (hr : HeapArithmetic bytes.length)
    (hb : bytes.length < 2^63 ∧ initial.length = 40 ∧ modelCall.input.toNat + bytes.length ≤ 2^64) :
    ∃ γ : GhostName, CallWitness alloyRlpHeapMultiLib allocatorHeapValidPlacement name
      (heapCallSpec allocatorHeapValidPlacement (modelContext γ) args bytes initial width result) modelCall := by
  obtain ⟨γ, m, hcl, hc, hm⟩ := initialized_model _ _ bytes initial hl
    (alloyRlpHeapMultiLib.fnAddr allocatorHeapValidPlacement name) (args modelCall)
  refine ⟨γ, modelState m _ (args modelCall), allocatorHeapValidPlacement_placeable, hcl, ⟨rfl, rfl, (by change (modelState Memory.empty 0#64 []).spAligned = true; decide +kernel)⟩, ?_⟩
  rw [heapCallSpec, satisfies_pure_sepConj]
  refine ⟨⟨modelState_args _ _ _ ha, rfl, by decide, by decide, by decide,
    hb.1, hb.2.1, hb.2.2, by decide, by decide, model_heap_fit γ m _ _ hc _ hr⟩, ?_⟩
  simpa only [callerData, libraryData, heapLibraryData, modelContext, modelCall,
    heapScratchBytes, sepConj_assoc, modelState, MultiPlacedLib.fnAddr] using hm

theorem tierCFreshWitness (name : String) (bytes initial : List UInt8) (result : HeapResult)
    (hl : ModelLayout alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement bytes initial)
    (hr : TierCArithmetic bytes.length)
    (hb : bytes.length < 2^63 ∧ initial.length = 40 ∧ modelCall.input.toNat + bytes.length ≤ 2^64)
    (ha : ArgsFit (decoderArgs bytes modelCall)) :
    ∃ γ : GhostName, CallWitness alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement name
      (tierCFreshSpec allocatorTierCValidPlacement (modelContext γ) bytes initial result) modelCall := by
  obtain ⟨γ, m, hcl, hc, hm⟩ := initialized_model _ _ bytes initial hl
    (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement name) (decoderArgs bytes modelCall)
  refine ⟨γ, modelState m _ (decoderArgs bytes modelCall), allocatorTierCValidPlacement_placeable, hcl, ⟨rfl, rfl, (by change (modelState Memory.empty 0#64 []).spAligned = true; decide +kernel)⟩, ?_⟩
  rw [tierCFreshSpec, tierCHeapCallSpec, satisfies_pure_sepConj]
  refine ⟨⟨modelState_args _ _ _ ha, ⟨⟨by decide, by decide, hb.1, hb.2.2⟩, hb.2.1⟩,
    rfl, by decide, (by intro _; decide), Proofs.tierCU64DecodeFundingResourcesFit_of_heap _ _ _
      (Proofs.tierCHeapResourcesFit_mono _ _ bytes.length _ (Proofs.tierC_decode_size_le bytes)
        (model_tierC_fit γ m _ _ hc bytes.length hr))⟩, ?_⟩
  simpa only [callerData, libraryData, tierCHeapLibraryData, modelContext, modelCall,
    heapScratchBytes, sepConj_assoc, modelState, MultiPlacedLib.fnAddr] using hm

theorem tierCCallWitness (name : String) (bytes initial : List UInt8) (n recordSize : Nat)
    (args : CallMemory → List (Reg × BitVec 64)) (domain : CallMemory → Prop)
    (before : GhostName → CallMemory → SepProp)
    (after : GhostName → CallMemory → MallocngBudget → SepProp) (ret : Nat)
    (hl : ModelLayout alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement bytes initial)
    (hr : TierCArithmetic n) (ha : ArgsFit (args modelCall)) (hd : domain modelCall)
    (hrecord : recordSize ≠ 0 → modelCall.output.toNat % 8 = 0 ∧
      modelCall.output.toNat + recordSize ≤ 2^64 ∧ modelCall.output ≠ 0#64)
    (hbefore : ∀ γ, callerData bytes initial ⊢
      before γ modelCall ∗ memRegion (modelSp - 8192#64) 8192) :
    ∃ γ : GhostName, CallWitness alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement name
      (tierCHeapCallSpec allocatorTierCValidPlacement (modelContext γ) n recordSize args domain
        (before γ) (after γ) ret) modelCall := by
  obtain ⟨γ, m, hcl, hc, hm⟩ := initialized_model _ _ bytes initial hl
    (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement name) (args modelCall)
  refine ⟨γ, modelState m _ (args modelCall), allocatorTierCValidPlacement_placeable, hcl,
    ⟨rfl, rfl, (by change (modelState Memory.empty 0#64 []).spAligned = true; decide +kernel)⟩, ?_⟩
  rw [tierCHeapCallSpec, satisfies_pure_sepConj]
  refine ⟨⟨modelState_args _ _ _ ha, hd, rfl, by decide, hrecord,
    model_tierC_fit γ m _ _ hc _ hr⟩, ?_⟩
  have hm' := Satisfies.mono (sepConj_mono_left (hbefore γ)) hm
  simpa only [libraryData, tierCHeapLibraryData, modelContext, modelCall,
    heapScratchBytes, sepConj_assoc, modelState, MultiPlacedLib.fnAddr] using hm'

/-- Construct the same initialized model under a proved weaker resource precondition. -/
theorem tierCCallWitness_resources (name : String) (bytes initial : List UInt8) (n recordSize : Nat)
    (args : CallMemory → List (Reg × BitVec 64)) (domain : CallMemory → Prop)
    (before : GhostName → CallMemory → SepProp)
    (after : GhostName → CallMemory → MallocngBudget → SepProp) (ret : Nat)
    (hl : ModelLayout alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement bytes initial)
    (hr : TierCArithmetic n) (ha : ArgsFit (args modelCall)) (hd : domain modelCall)
    (hrecord : recordSize ≠ 0 → modelCall.output.toNat % 8 = 0 ∧
      modelCall.output.toNat + recordSize ≤ 2^64 ∧ modelCall.output ≠ 0#64)
    (hbefore : ∀ γ, callerData bytes initial ⊢
      before γ modelCall ∗ memRegion (modelSp - 8192#64) 8192)
    (resources : HeapContext → Nat → State → Prop)
    (hresources : ∀ γ s, TierCHeapResourcesFit (modelContext γ) n s →
      resources (modelContext γ) n s) :
    ∃ γ : GhostName, CallWitness alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement name
      (tierCHeapCallSpec allocatorTierCValidPlacement (modelContext γ) n recordSize args domain
        (before γ) (after γ) ret resources) modelCall := by
  obtain ⟨γ, m, hcl, hc, hm⟩ := initialized_model _ _ bytes initial hl
    (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement name) (args modelCall)
  refine ⟨γ, modelState m _ (args modelCall), allocatorTierCValidPlacement_placeable, hcl,
    ⟨rfl, rfl, (by change (modelState Memory.empty 0#64 []).spAligned = true; decide +kernel)⟩, ?_⟩
  rw [tierCHeapCallSpec, satisfies_pure_sepConj]
  refine ⟨⟨modelState_args _ _ _ ha, hd, rfl, by decide, hrecord,
    hresources γ _ (model_tierC_fit γ m _ _ hc _ hr)⟩, ?_⟩
  have hm' := Satisfies.mono (sepConj_mono_left (hbefore γ)) hm
  simpa only [libraryData, tierCHeapLibraryData, modelContext, modelCall,
    heapScratchBytes, sepConj_assoc, modelState, MultiPlacedLib.fnAddr] using hm'

theorem CallExercised.witness {α : Type} {lib : MultiPlacedLib} {mpl : MultiPlacement}
    {name : String} {spec : Spec α} {x : α}
    (h : CallExercised lib mpl name spec x) : CallWitness lib mpl name spec x := by
  obtain ⟨s, sf, i, off, _, hp, hc, he, hm, _⟩ := h
  exact ⟨s, hp, hc, he, hm⟩

def ProgramWitness {α : Type} (prog : Program) (entry : BitVec 64) (spec : Spec α) (x : α) : Prop :=
  ∃ s : State, AapcsEntry s entry ∧ prog.CodeLoaded s.mem ∧ s.mem ⊨ spec.pre x s

def ProgramExercised {α : Type} (prog : Program) (entry : BitVec 64) (spec : Spec α) (x : α) : Prop :=
  ∃ s sf : State, AapcsEntry s entry ∧ prog.CodeLoaded s.mem ∧ s.mem ⊨ spec.pre x s ∧
    Steps prog s sf ∧ SubroutineOutcome spec x emp s sf

theorem ProgramWitness.exercise {α : Type} {prog : Program} {entry : BitVec 64} {spec : Spec α} {x : α}
    (hw : ProgramWitness prog entry spec x) (ok : subroutine_ok prog entry spec) :
    ProgramExercised prog entry spec x := by
  obtain ⟨s, he, hc, hm⟩ := hw
  have hpre : s.mem ⊨ spec.pre x s ∗ emp := by simpa only [sepConj_emp] using hm
  obtain ⟨sf, hs, ho⟩ := reaches_outcome_iff.mp
    (subroutine_ok_iff.mp ok x emp s he.1 he.2.1 hpre he.2.2) hc
  exact ⟨s, sf, he, hc, hm, hs, ho⟩

end CaseStudies.AlloyRlp.NonVacuity
