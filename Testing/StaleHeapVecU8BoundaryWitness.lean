module

public import CaseStudies.AlloyRlp.Testing.StaleHeapVecU8BoundaryMachine

/-! Satisfiability and actual-execution certificates for the sealed caller.
The caller is constructed without assuming any ordinary heap is satisfiable.
The counterexample preserves the allocator premise whenever it is supplied;
it does not assert that a restricted-stock AllocatorContract is inhabited. -/

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.BoundaryWitness
open Arm64 Arm64.Obj Arm64.Process ProofLib
open VerifiedLibraries.Mallocng
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem segmentCell_of_mem (segs : List Segment)
    (hd : segs.Pairwise fun s t => RangesDisjoint s.base s.bytes.length t.base t.bytes.length)
    (sg : Segment) (hm : sg ∈ segs) (a : Nat)
    (ha : sg.base ≤ a ∧ a < sg.base + sg.bytes.length) :
    segmentCell segs a = some (some sg.perm, sg.bytes[a-sg.base]!) := by
  induction segs with
  | nil => simp at hm
  | cons s ss ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [segmentCell, ha]
    · have hnot : ¬ (s.base ≤ a ∧ a < s.base + s.bytes.length) := by
        have hdisj := hd.1 sg hm
        unfold RangesDisjoint at hdisj
        omega
      simpa only [segmentCell, List.findSome?_cons, hnot, ↓reduceIte] using ih hd.2 hm

theorem segmentMemory_holdsBytes (segs : List Segment)
    (hd : segs.Pairwise fun s t => RangesDisjoint s.base s.bytes.length t.base t.bytes.length)
    (sg : Segment) (hm : sg ∈ segs)
    (hb : sg.base + sg.bytes.length < 2^64)
    (hp : sg.perm.rwx = sg.perm) (hl : sg.perm.lazyFree = false) :
    HoldsBytes (segmentMemory segs) (BitVec.ofNat 64 sg.base) sg.bytes (fun _ => sg.perm) := by
  intro i hi
  have ha : (BitVec.ofNat 64 sg.base + BitVec.ofNat 64 i).toNat = sg.base+i := by
    bv_omega
  have hc := segmentCell_of_mem segs hd sg hm (sg.base+i) (by omega)
  simp only [Nat.add_sub_cancel_left] at hc
  dsimp only [Memory.read8, Memory.perm, Memory.isLazyFree, segmentMemory]
  rw [ha, hc]
  exact ⟨by simp [hi], congrArg some hp, hl⟩

theorem witness_segments_disjoint : witnessSegments.Pairwise fun s t =>
    RangesDisjoint s.base s.bytes.length t.base t.bytes.length := by decide +kernel

theorem witness_segments_valid : witnessSegments.all (fun s => decide
    (s.base + s.bytes.length < 2^64 ∧ s.perm.rwx = s.perm ∧ s.perm.lazyFree = false)) = true := by
  decide +kernel

theorem witness_segment_holds (sg : Segment) (hm : sg ∈ witnessSegments) :
    HoldsBytes witnessMemory (BitVec.ofNat 64 sg.base) sg.bytes (fun _ => sg.perm) := by
  have hv := List.all_eq_true.mp witness_segments_valid sg hm
  simp only [decide_eq_true_eq] at hv
  exact segmentMemory_holdsBytes _ witness_segments_disjoint sg hm hv.1 hv.2.1 hv.2.2

theorem witness_codeLoaded : alloyRlpHeapMultiLib.CodeLoaded witnessMpl witnessMemory := by
  intro j hj
  have hm : (⟨(witnessMpl.base j).toNat,
      (alloyRlpHeapMultiLib.blockProgram witnessMpl j).code, .rx⟩ : Segment) ∈ witnessSegments := by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hh := witness_segment_holds _ hm
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hh
  have ht := witness_placeable.blocks_ok j hj
  refine Program.CodeLoaded.intro ?_ ?_ hh
  · change (witnessMpl.base j).toNat % 4 = 0
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero ht.align_pos.2)
        (Nat.dvd_of_mod_eq_zero ht.base_aligned))
  · change (witnessMpl.base j).toNat +
      ((alloyRlpHeapMultiLib.blockLib j).text.patched
        (alloyRlpHeapMultiLib.blockPlacement witnessMpl j)).length ≤ 2^64
    have heq : (alloyRlpHeapMultiLib.blockLib j).text = alloyRlpHeapMultiLib.blocks[j] := by
      simp [MultiPlacedLib.blockLib, List.getD, hj]
    rw [heq, CodeBlock.length_patched_of_aligned _ ht.len_aligned]
    exact ht.no_wrap

def segmentOwn (sg : Segment) : SepProp :=
  if sg.perm = .ro then (BitVec.ofNat 64 sg.base) ↦ᵣ sg.bytes
  else (BitVec.ofNat 64 sg.base) ↦ₛ sg.bytes

def segmentsOwn : List Segment → SepProp
  | [] => emp
  | sg :: ss => segmentOwn sg ∗ segmentsOwn ss

theorem owned_supported (ss : List Segment)
    (hd : ss.Pairwise fun s t => RangesDisjoint s.base s.bytes.length t.base t.bytes.length)
    (hm : ∀ sg ∈ ss, sg ∈ witnessSegments)
    (hp : ∀ sg ∈ ss, sg.perm = .ro ∨ sg.perm = .rw) :
    SupportedOn 0#64 (fun a => ∃ sg ∈ ss, sg.base ≤ a ∧ a < sg.base + sg.bytes.length)
      witnessMemory (segmentsOwn ss) := by
  induction ss with
  | nil =>
    have he := SupportedOn.of_holdsBytes_rw (b := 0#64) (off := 0)
      (m := witnessMemory) (bs := []) (by decide) (by intro i hi; simp at hi)
    apply (by simpa only [BitVec.zero_add, pointsToBytes_nil, List.length_nil, Nat.zero_add] using he :
      SupportedOn 0#64 (fun k => 0 ≤ k ∧ k < 0) witnessMemory emp).widen
    intro k hk
    omega
  | cons sg ss ih =>
    rw [List.pairwise_cons] at hd
    have hsg := hm sg (by simp)
    have hh := witness_segment_holds sg hsg
    have hv := List.all_eq_true.mp witness_segments_valid sg hsg
    simp only [decide_eq_true_eq] at hv
    have hs : SupportedOn 0#64 (fun k => sg.base ≤ k ∧ k < sg.base + sg.bytes.length)
        witnessMemory (segmentOwn sg) := by
      rcases hp sg (by simp) with hro | hrw
      · have ho := SupportedOn.of_holdsBytes_ro (b := 0#64) (off := sg.base)
          hv.1 (by simpa only [BitVec.zero_add, hro] using hh)
        simpa only [segmentOwn, hro, ↓reduceIte, BitVec.zero_add] using ho
      · have ho := SupportedOn.of_holdsBytes_rw (b := 0#64) (off := sg.base)
          hv.1 (by simpa only [BitVec.zero_add, hrw] using hh)
        simpa only [segmentOwn, hrw, show Perm.rw ≠ Perm.ro by decide, ↓reduceIte,
          BitVec.zero_add] using ho
    have ht := ih hd.2 (fun s h => hm s (by simp [h])) (fun s h => hp s (by simp [h]))
    have hc : ∀ a, (sg.base ≤ a ∧ a < sg.base + sg.bytes.length) →
        (∃ s ∈ ss, s.base ≤ a ∧ a < s.base + s.bytes.length) → False := by
      intro a h1 h2
      obtain ⟨s, hmem, h2⟩ := h2
      have hx := hd.1 s hmem
      unfold RangesDisjoint at hx
      omega
    apply (hs.sepConj ht hc).widen
    intro a ha
    rcases ha with ha | ⟨s, hm, ha⟩
    · exact ⟨sg, by simp, ha⟩
    · exact ⟨s, by simp [hm], ha⟩

theorem witness_owned : witnessMemory ⊨ segmentsOwn witnessOwnedSegments := by
  apply (owned_supported witnessOwnedSegments (by decide +kernel)
    (fun sg hm => List.mem_append_right _ hm) ?_).satisfies
  have hp : witnessOwnedSegments.all (fun sg => decide (sg.perm = .ro ∨ sg.perm = .rw)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using hp

theorem segmentsOwn_append (ss tt : List Segment) :
    segmentsOwn (ss ++ tt) = segmentsOwn ss ∗ segmentsOwn tt := by
  induction ss with
  | nil => simp only [List.nil_append, segmentsOwn, emp_sepConj]
  | cons s ss ih => simp only [List.cons_append, segmentsOwn, ih, sepConj_assoc]

theorem segmentsOwn_eq_sepAll (ss : List Segment) :
    segmentsOwn ss = sepAll (ss.map segmentOwn) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases ss with
    | nil => simp only [segmentsOwn, List.map_cons, List.map_nil, sepAll, sepConj_emp]
    | cons t tt => simp only [segmentsOwn, List.map_cons, sepAll] at ih ⊢; rw [ih]

theorem witness_data_own : segmentsOwn witnessDataSegments = heapLibraryData witnessMpl := by
  rw [segmentsOwn_eq_sepAll]
  dsimp only [witnessDataSegments, heapLibraryData]
  rw [List.map_map]
  congr 1

theorem witness_resources : witnessMemory ⊨
    inputBytes 0x2000000#64 [0xc1, 0x01] ∗
    pointsToBytes 0x2001000#64 (List.replicate 40 0#8) ∗
    memRegion 0x20fe000#64 8192 ∗ heapLibraryData witnessMpl ∗
    MallocngRuntime (heapMallocngAddrs witnessMpl) 0x2200000#64 := by
  have hm := witness_owned
  rw [witnessOwnedSegments, segmentsOwn_append, witness_data_own] at hm
  dsimp only [witnessCallerSegments, segmentsOwn, segmentOwn] at hm
  simp only [show Perm.rw ≠ Perm.ro by decide, ↓reduceIte, sepConj_emp] at hm
  have hstack := pointsToBytes_entails_memRegion 0x20fe000#64 (List.replicate 8192 0#8)
  simp only [List.length_replicate] at hstack
  apply Satisfies.mono ?_ hm
  apply Entails.trans (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left hstack))))
  dsimp only [inputBytes, MallocngRuntime]
  have he : pointsToBytes 0x21fff5c#64 (List.replicate 4 0#8) =
      pointsTo32 (0x2200000#64 - 0xa4#64) 0#32 := by
    rw [pointsTo32_eq_pointsToBytes]; rfl
  have hp : pointsToBytes (BitVec.ofNat 64 ((witnessRho "__libc").toNat + 48))
      (bytesLE 8 4096#64) =
      pointsTo64 ((heapMallocngAddrs witnessMpl).libc + 48#64) 4096#64 := by
    rw [pointsTo64_eq_pointsToBytes]; rfl
  rw [he, hp, pointsToBytes_singleton]
  have hl : BitVec.ofNat 64 ((witnessRho "__libc").toNat + 3) =
      (heapMallocngAddrs witnessMpl).libc + 3#64 := by rfl
  rw [hl]
  have herr : pointsTo32 (0x2200000#64 - 0xa4#64) 0#32 ⊢
      ∃∗ errnoVal : BitVec 32, pointsTo32 (0x2200000#64 - 0xa4#64) errnoVal :=
    Entails.sepExists_right 0#32 (Entails.refl _)
  apply Entails.trans (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left herr)))))
  change _ ⊢ pointsToBytesRO 0x2000000#64 [0xc1#8, 0x01#8] ∗ _
  sep_entail

def witnessContext (J : MallocngIface) : HeapContext :=
  { iface := sealedIface J, γ := 0, tp := 0x2200000#64, brkStart := 0#64,
    budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0x100000#64, 0x2200000)] }

def witnessCall : CallMemory := { input := 0x2000000#64, output := 0x2001000#64, sp := 0x2100000#64 }

theorem segmentMemory_covered (ss : List Segment) (a : BitVec 64)
    (hm : ((segmentMemory ss).perm a).mapped = true) :
    ∃ sg ∈ ss, sg.base ≤ a.toNat ∧ a.toNat < sg.base + sg.bytes.length := by
  induction ss with
  | nil => simp [segmentMemory, segmentCell, Memory.perm] at hm
  | cons s ss ih =>
    by_cases hx : s.base ≤ a.toNat ∧ a.toNat < s.base + s.bytes.length
    · exact ⟨s, by simp, hx⟩
    · have ht : ((segmentMemory ss).perm a).mapped = true := by
        simpa only [segmentMemory, Memory.perm, segmentCell, List.findSome?_cons,
          hx, ↓reduceIte] using hm
      obtain ⟨s, hs, ha⟩ := ih ht
      exact ⟨s, by simp [hs], ha⟩

theorem witness_fit (J : MallocngIface) : HeapResourcesFit (witnessContext J) 2 witnessStart := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change heapMaxRequest 2 ≤ MallocngMaxAllocSize
    decide +kernel

  · change heapMappedReserve (witnessContext J) 2 + heapStepReserve (witnessContext J) 2 ≤ 2^40
    dsimp only [heapMappedReserve, heapStepReserve, heapPeakCount, heapPeakCost,
      witnessContext, mallocngZeroBudget]
    decide +kernel
  · intro a ha
    obtain ⟨sg, hsg, hlo, hhi⟩ := segmentMemory_covered witnessSegments a ha
    have hcov : witnessSegments.all (fun sg => decide
        (0x100000 ≤ sg.base ∧ sg.base + sg.bytes.length ≤ 0x2300000)) = true := by decide +kernel
    have hb := List.all_eq_true.mp hcov sg hsg
    simp only [decide_eq_true_eq] at hb
    change MallocngInIntervals [(0x100000#64, 0x2200000)] a
    exact ⟨(0x100000#64, 0x2200000), by simp, by simp; omega⟩
  · intro iv hi
    simp only [witnessContext, List.mem_singleton] at hi
    subst iv
    decide +kernel
  · change (0x10000 : Nat) + 0x2200000 + heapMappedReserve (witnessContext J) 2 +
        (1 + 80 + 2 * heapPeakCount (witnessContext J)) *
          (heapStepReserve (witnessContext J) 2 + 4096) +
        heapStepReserve (witnessContext J) 2 ≤ 2^48
    dsimp only [heapMappedReserve, heapStepReserve, heapPeakCount, heapPeakCost,
      witnessContext, mallocngZeroBudget]
    decide +kernel

theorem witness_steps : Steps (alloyRlpHeapMultiLib.blockProgram witnessMpl 12)
    witnessStart (runStepsPure 200 witnessStart) := by
  have hs := runSteps_steps pureMem_hooksKeepFrozen 200 witnessStart
  rw [← runStepsPure_eq] at hs
  apply Steps.of_sameHooks (P := alloyRlpHeapMultiLib.blockProgram witnessMpl 12)
    (Q := Program.pureMem) ?_ rfl hs
  intro pc
  simp only [MultiPlacedLib.externAt?_blockProgram_none]
  rfl

theorem witness_not_ok_of_pre (J : MallocngIface)
    (hp : witnessMemory ⊨ (Testing.staleHeapCallSpec witnessMpl (witnessContext J)
      (decoderArgs [0xc1, 0x01]) [0xc1, 0x01] (List.replicate 40 0) 1
      (decodeVecU8Result [0xc1, 0x01])).pre witnessCall witnessStart) :
    ¬ subroutine_ok (alloyRlpHeapMultiLib.blockProgram witnessMpl 12)
      (alloyRlpHeapMultiLib.fnAddr witnessMpl "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded witnessMpl
        (Testing.staleHeapCallSpec witnessMpl (witnessContext J) (decoderArgs [0xc1, 0x01])
          [0xc1, 0x01] (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01]))) := by
  intro hok
  have hp' : witnessStart.mem ⊨
      (alloyRlpHeapMultiLib.withCodeLoaded witnessMpl
        (Testing.staleHeapCallSpec witnessMpl (witnessContext J) (decoderArgs [0xc1, 0x01])
          [0xc1, 0x01] (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01]))).pre
            witnessCall witnessStart ∗ emp := by
    change witnessMemory ⊨ _
    simpa only [MultiPlacedLib.withCodeLoaded, sepConj_emp, satisfies_sepConj_pure,
      witnessStart, State.writeReg64]
      using And.intro hp witness_codeLoaded
  have hpc : witnessStart.pc = alloyRlpHeapMultiLib.fnAddr witnessMpl "rlp_decode_vec_u8" := by
    decide +kernel
  obtain ⟨sf, hs, ho⟩ := reaches_outcome_iff.1 (subroutine_ok_iff.1 hok witnessCall emp
    witnessStart hpc rfl hp' (by decide +kernel)) (witness_codeLoaded 12 (by decide))
  have hout := (sealed_heap_outcome_iff_oom J witnessMpl (witnessContext J)
    (decoderArgs [0xc1, 0x01]) [0xc1, 0x01] (List.replicate 40 0) 1
    (decodeVecU8Result [0xc1, 0x01]) witnessCall emp witnessStart sf
    (by decide) (by decide)).1 ho
  exact heap_no_oom_of_terminal witness_steps
    (by rw [witness_fault]; intro h; cases h)
    (by rw [witness_fault]; intro h; cases h) ⟨sf, hs, hout.1⟩


theorem witness_pre (J : MallocngIface) : witnessMemory ⊨
    (Testing.staleHeapCallSpec witnessMpl (witnessContext J) (decoderArgs [0xc1, 0x01])
      [0xc1, 0x01] (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01])).pre
        witnessCall witnessStart := by
  have hc := witness_codeLoaded
  have h0 := hc 0 (by decide)
  have hpos : 0 < (alloyRlpHeapMultiLib.blockProgram witnessMpl 0).code.length := by decide +kernel
  have hperm : witnessMemory.perm (witnessMpl.base 0) = some Perm.rx := by
    simpa only [MultiPlacedLib.blockProgram, PlacedLib.program,
      MultiPlacedLib.blockPlacement, BitVec.add_zero] using h0.perm_eq 0 hpos
  have hlazy : witnessMemory.isLazyFree (witnessMpl.base 0) = false := by
    simpa only [MultiPlacedLib.blockProgram, PlacedLib.program,
      MultiPlacedLib.blockPlacement, BitVec.add_zero] using h0.isLazyFree_eq 0 hpos
  have hm := sealed_marker_intro hperm hlazy (heap_codeLoaded_base_byte hc) witness_resources
  have hfit := witness_fit J
  have hpure :
      (∀ rv ∈ decoderArgs [0xc1, 0x01] witnessCall, witnessStart.readReg64 rv.1 = rv.2) ∧
      witnessStart.sp = witnessCall.sp ∧ heapScratchBytes ≤ witnessCall.sp.toNat ∧
      witnessCall.input ≠ 0#64 ∧ witnessCall.output ≠ 0#64 ∧
      ([0xc1, 0x01] : List UInt8).length < 2^63 ∧ (List.replicate 40 (0 : UInt8)).length = 40 ∧
      witnessCall.input.toNat + 2 ≤ 2^64 ∧ witnessCall.output.toNat + 40 ≤ 2^64 ∧
      witnessCall.output.toNat % 8 = 0 ∧ HeapResourcesFit (witnessContext J) 2 witnessStart := by
    refine ⟨?_, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, hfit⟩
    intro rv hv
    simp only [decoderArgs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide +kernel
  have hm' := Satisfies.pure_intro hpure hm
  apply Satisfies.mono ?_ hm'
  dsimp only [Testing.staleHeapCallSpec, heapCallSpec, witnessContext, MallocngEnv, sealedIface, sealedCore]
  simp only [and_self, pure_true, emp_sepConj]
  have hstate : witnessStart.tpidrEl0 = 0x2200000#64 ∧ witnessStart.brkStart = 0#64 := by
    decide +kernel
  simp only [hstate, and_self, pure_true, emp_sepConj]
  change _ ⊢ ⌜_⌝ ∗ inputBytes 0x2000000#64 [0xc1, 0x01] ∗
    pointsToBytes 0x2001000#64 (List.replicate 40 0#8) ∗ memRegion 0x20fe000#64 8192 ∗
    heapLibraryData witnessMpl ∗
    ((witnessMpl.base 0 ↦₈ᵣ 0x0b#8) ∗
      MallocngRuntime (heapMallocngAddrs witnessMpl) 0x2200000#64)
  sep_entail

theorem witness_not_ok (J : MallocngIface) :
    ¬ subroutine_ok (alloyRlpHeapMultiLib.blockProgram witnessMpl 12)
      (alloyRlpHeapMultiLib.fnAddr witnessMpl "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded witnessMpl
        (Testing.staleHeapCallSpec witnessMpl (witnessContext J) (decoderArgs [0xc1, 0x01])
          [0xc1, 0x01] (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01]))) :=
  witness_not_ok_of_pre J (witness_pre J)

/-- Failure of the whole placement-generic reviewed export, by applying it
to the explicit legal placement. No allocator premise is needed to establish
this failure for the constructed context. -/
theorem witness_not_subroutineOk (J : MallocngIface) :
    ¬ alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
      (fun mpl => Testing.staleHeapCallSpec mpl (witnessContext J) (decoderArgs [0xc1, 0x01])
        [0xc1, 0x01] (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01])) := by
  rintro ⟨_, i, off, hl, hk⟩
  have hl' : lookupBlockSym "rlp_decode_vec_u8" alloyRlpHeapMultiLib.blocks = some (12, 0) := by
    decide
  rw [hl'] at hl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl.symm)
  exact witness_not_ok J (hk witnessMpl witness_placeable)

/-- The literal reviewed target is incompatible with any supplied top-facts
interface, using its law-preserving sealed extension and a real faulting run.
The top-facts witness remains explicit; no existence axiom is introduced. -/
theorem witness_refutes_reviewed_target (J : MallocngIface) (hf : MallocngTopFacts J) :
    ¬ Testing.StaleDecodeVecU8Correct := by
  intro hok
  exact witness_not_subroutineOk J
    (hok (witnessContext J) (sealed_topFacts J hf) [0xc1, 0x01] (List.replicate 40 0))

/-- In particular the missing derivation cannot be repaired just by supplying
the single reviewed allocator premise. From any such premise we construct a
context satisfying that same bundle whose reviewed placed triple is false.
No interface law, heap satisfiability or execution premise is added. -/
theorem witness_allocator_counterexample (J : MallocngIface)
    (hAlloc : AllocatorContract J witnessMpl) :
    ∃ h : HeapContext, AllocatorContract h.iface witnessMpl ∧
      ¬ subroutine_ok (alloyRlpHeapMultiLib.blockProgram witnessMpl 12)
        (alloyRlpHeapMultiLib.fnAddr witnessMpl "rlp_decode_vec_u8")
        (alloyRlpHeapMultiLib.withCodeLoaded witnessMpl
          (Testing.staleHeapCallSpec witnessMpl h (decoderArgs [0xc1, 0x01])
            [0xc1, 0x01] (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01]))) :=
  ⟨witnessContext J, sealed_allocatorContract hAlloc, witness_not_ok J⟩

/-- The obstruction already applies to the exact placed proof shape with a
single allocator premise at that placement. It needs no allocator family,
extra interface law, caller-satisfiability or execution assumption. The
allocator witness remains conditional on the supplied named premise. -/
theorem witness_no_placed_allocator_derivation (J : MallocngIface)
    (hAlloc : AllocatorContract J witnessMpl) :
    ¬ (∀ (h : HeapContext) (mpl : MultiPlacement),
      alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract h.iface mpl →
      ∀ bytes initial : List UInt8,
        subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 12)
          (alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_vec_u8")
          (alloyRlpHeapMultiLib.withCodeLoaded mpl
            (Testing.staleHeapCallSpec mpl h (decoderArgs bytes) bytes initial 1
              (decodeVecU8Result bytes)))) := by
  intro hcorrect
  obtain ⟨h, ha, hbad⟩ := witness_allocator_counterexample J hAlloc
  exact hbad (hcorrect h witnessMpl witness_placeable ha
    [0xc1, 0x01] (List.replicate 40 0))

/-- Both bundles can be retained simultaneously in the counterexample. The
allocator assumption is transported, never proved by vacuity for ordinary
modes and never replaced with an axiom. -/
theorem witness_bundles_counterexample (J : MallocngIface) (hf : MallocngTopFacts J)
    (hAlloc : AllocatorContract J witnessMpl) :
    ∃ h : HeapContext, MallocngTopFacts h.iface ∧ AllocatorContract h.iface witnessMpl ∧
      ¬ alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
        (fun mpl => Testing.staleHeapCallSpec mpl h (decoderArgs [0xc1, 0x01])
          [0xc1, 0x01] (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01])) :=
  ⟨witnessContext J, sealed_topFacts J hf, sealed_allocatorContract hAlloc,
    witness_not_subroutineOk J⟩

/-- Supplying the allocator premise at every placement does not close the
boundary. The same single extended interface preserves that entire family,
while the reviewed export still fails at the explicit legal placement.
No existence of an allocator bundle is assumed beyond the named premise. -/
theorem witness_uniform_allocator_counterexample (J : MallocngIface)
    (hAlloc : ∀ mpl, AllocatorContract J mpl) :
    ∃ h : HeapContext, (∀ mpl, AllocatorContract h.iface mpl) ∧
      ¬ alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
        (fun mpl => Testing.staleHeapCallSpec mpl h (decoderArgs [0xc1, 0x01])
          [0xc1, 0x01] (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01])) :=
  ⟨witnessContext J, fun mpl => sealed_allocatorContract (hAlloc mpl),
    witness_not_subroutineOk J⟩

/-- The all-input, arbitrary-interface derivation from only the allocator
family is impossible whenever that family has a witness. This is a negative
certificate about the requested proof shape, not an alternate heap contract
or a claim that the concrete initialized allocator faults. -/
theorem witness_no_unrestricted_allocator_derivation (J : MallocngIface)
    (hAlloc : ∀ mpl, AllocatorContract J mpl) :
    ¬ (∀ h : HeapContext, (∀ mpl, AllocatorContract h.iface mpl) →
      ∀ bytes initial : List UInt8,
        alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
          (fun mpl => Testing.staleHeapCallSpec mpl h (decoderArgs bytes) bytes initial 1
            (decodeVecU8Result bytes))) := by
  intro hcorrect
  obtain ⟨h, ha, hbad⟩ := witness_uniform_allocator_counterexample J hAlloc
  exact hbad (hcorrect h ha [0xc1, 0x01] (List.replicate 40 0))

end CaseStudies.AlloyRlp.Proofs.BoundaryWitness
