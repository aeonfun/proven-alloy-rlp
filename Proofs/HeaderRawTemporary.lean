module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocResume
public import CaseStudies.AlloyRlp.Proofs.HeaderRawDescriptorMemory
public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanComplete
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Oom
public import ProofLib.Process.OracleEq

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Common live state at the output-allocation request, after either the
cache copy or the complete second scan. -/
def rawTemporaryRegs (s0 sf : State) (data : BitVec 64) (count : Nat) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
  sf.readReg64 .x1 = s0.readReg64 .x1 ∧ sf.readReg64 .x2 = s0.readReg64 .x2 ∧
  sf.readReg64 .x19 = data ∧ sf.readReg64 .x22 = BitVec.ofNat 64 count ∧
  sf.readReg64 .x23 = s0.readReg64 .x23 ∧
  sf.readReg64 .x24 = BitVec.ofNat 64 count ∧
  sf.readReg64 .x29 = s0.readReg64 .x29 ∧
  calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- At the small-count memcpy entry the actual stock implementation copies
the exact cached descriptors and returns both source and destination. -/
theorem raw_memcpy_descriptors [RlpRawPlaced] (s0 : State)
    (input data cache : BitVec 64) (spans : List (Nat × Nat))
    (hb : 16 * spans.length < 2^64)
    (hx0 : s0.readReg64 .x0 = data) (hx1 : s0.readReg64 .x1 = cache)
    (hx2 : s0.readReg64 .x2 = BitVec.ofNat 64 (16 * spans.length))
    (hpc : s0.pc = rawMpl.base 19) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion data (16 * spans.length) ∗ rawSliceDescriptors cache input spans)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .x0 = data ∧ ProofLib.StdStartup.StdStatePreserved s0 sf)
        (rawSliceDescriptors data input spans ∗ rawSliceDescriptors cache input spans)) := by
  have hcall := raw_memcpy_any (rawPC16.rebase rawPl16.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  rw [rawSliceDescriptors_bytes]
  refine SepWP.call_subroutine_frame hcall
    (x := (data, cache, (rawSliceDescriptorBytes input spans).map UInt8.toBitVec))
    (F := emp) hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, ProofLib.StdStartup.stdMemcpySpec,
      hcl, hx0, hx1, hx2, List.length_map, rawSliceDescriptorBytes_length, hb] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, ProofLib.StdStartup.stdMemcpySpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, ProofLib.StdStartup.stdMemcpySpec] at hm
  · intro sf hpcf hrunf hspf hcsf
    simp only [MultiPlacedLib.withCodeLoaded, ProofLib.StdStartup.stdMemcpySpec, sepConj_emp]
    apply SepWP.pure_elim
    rintro ⟨h0, hstd⟩
    apply SepWP.done hpcf hrunf
    refine ⟨⟨hspf, hcsf, h0, hstd⟩, ?_⟩
    repeat rw [rawSliceDescriptors_bytes]
    exact Entails.refl _
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, ProofLib.StdStartup.stdMemcpySpec] at hm

/-- The memcpy execution also preserves the oracle and symbol table. These
facts follow from the actual hook-free standard-handler steps. -/
theorem raw_memcpy_descriptors_preserved [RlpRawPlaced] (s0 : State)
    (input data cache : BitVec 64) (spans : List (Nat × Nat))
    (hb : 16 * spans.length < 2^64)
    (hx0 : s0.readReg64 .x0 = data) (hx1 : s0.readReg64 .x1 = cache)
    (hx2 : s0.readReg64 .x2 = BitVec.ofNat 64 (16 * spans.length))
    (hpc : s0.pc = rawMpl.base 19) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion data (16 * spans.length) ∗ rawSliceDescriptors cache input spans)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .x0 = data ∧ ProofLib.StdStartup.StdStatePreserved s0 sf ∧
        MallocngProcPreserved s0 sf)
        (rawSliceDescriptors data input spans ∗ rawSliceDescriptors cache input spans)) := by
  refine SepWP.mono (heapVecU8_sepPost_with_steps
    (raw_memcpy_descriptors s0 input data cache spans hb hx0 hx1 hx2 hpc hrun hsp hcl)) ?_
  intro sf Q _ _ ⟨⟨hs, hspf, hcsf, h0f, hstd⟩, hQ⟩
  refine ⟨⟨hspf, hcsf, h0f, hstd, ?_⟩, hQ⟩
  have hor := hs.oracle_eq_of_standard rfl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  have hsy := hs.symtab_eq
  unfold ProofLib.StdStartup.StdStatePreserved MallocngProcPreserved at *
  exact ⟨hstd.1, hstd.2.1, hstd.2.2.1, hstd.2.2.2.2.2.1, hor, hsy, hstd.2.2.2.1⟩

/-- Small-count normal continuation through actual stock memcpy, returning
all 512 cache bytes and the exact temporary descriptor array. -/
theorem raw_small_temporary [RlpRawPlaced] (s0 : State)
    (input data : BitVec 64) (spans : List (Nat × Nat))
    (hc : spans.length ≤ 32) (hn : data ≠ 0#64)
    (hx0 : s0.readReg64 .x0 = data)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 (16 * spans.length))
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 spans.length)
    (hpc : s0.pc = rawPl16.base + 940#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 984#64) s0
      (rawScanCachePost (s0.sp + 16#64) input 0 spans ∗
        memRegion data (16 * spans.length))
      (sepPost (fun sf => sf.sp = s0.sp ∧
        sf.readReg64 .x0 = s0.readReg64 .x20 ∧
        sf.readReg64 .x1 = s0.readReg64 .x24 ∧
        sf.readReg64 .x2 = s0.readReg64 .x25 ∧
        sf.readReg64 .x19 = data ∧ sf.readReg64 .x22 = BitVec.ofNat 64 spans.length ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 spans.length ∧
        sf.readReg64 .x29 = s0.readReg64 .x29 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail)
        (memRegion (s0.sp + 16#64) 512 ∗ rawSliceDescriptors data input spans)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := rawMpl.base 19) hcl
  refine SepWP.bind_sepPost (raw_small_to_memcpy s0 data hn hx0 hpc hrun)
    (F := rawScanCachePost (s0.sp + 16#64) input 0 spans ∗
      memRegion data (16 * spans.length)) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspm : sm.sp = s0.sp := hm.1
  have h2m : sm.readReg64 .x2 = BitVec.ofNat 64 (16 * spans.length) := by simp_all
  have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hcopy := raw_memcpy_descriptors_preserved sm input data (s0.sp + 16#64) spans
    (by omega) hm.2.1 hm.2.2.1 h2m hpcm hrunm hspal hclm
  have hlrm : sm.readReg64 .lr = rawPl16.base + 960#64 := by simp_all
  rw [hlrm] at hcopy
  refine SepWP.bind_sepPost hcopy
    (F := rawScanCacheTail (s0.sp + 16#64) spans.length) ?_ ?_
  · rw [rawScanCachePost_descriptors _ _ _ _ (by omega)]
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.zero_add]
    sep_entail
  · intro sn hpcn hrunn ⟨hspn, hcsn, h0n, hstdn, hprocn⟩
    have htail := SepWP.lift_noSyscalls
      (prog := rawPC16.rebase rawPl16.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (raw_small_after_memcpy sn hpcn hrunn)
    have htail' : SepWP _ _ _ _ (sepPost (fun sf =>
        ProofLib.NonSyscallPreserved sn sf ∧ _) emp) :=
      SepWP.mono htail (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    refine SepWP.done_sepPost htail'
      (F := rawSliceDescriptors data input spans ∗
        rawSliceDescriptors (s0.sp + 16#64) input spans ∗
        rawScanCacheTail (s0.sp + 16#64) spans.length) (by sep_entail) ?_ ?_
    · intro sf _ _ ⟨hvt, hf⟩
      simp only [CalleeSavedPreserved, MallocngProcPreserved, Reg.x19, Reg.x20,
        Reg.x21, Reg.x22, Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28,
        Reg.x29, Reg.fp] at hm hcsn hf ⊢
      simp only [ProofLib.NonSyscallPreserved] at hvt
      simp only [ProofLib.StdStartup.StdStatePreserved] at hstdn
      have hpermn : sn.mem.perm = sm.mem.perm := funext hstdn.2.2.2.2.2.2.2
      simp_all
    · have hcache : rawSliceDescriptors (s0.sp + 16#64) input spans ∗
          rawScanCacheTail (s0.sp + 16#64) spans.length ⊢ memRegion (s0.sp + 16#64) 512 := by
        rw [← show rawScanCachePost (s0.sp + 16#64) input 0 spans =
            rawSliceDescriptors (s0.sp + 16#64) input spans ∗
              rawScanCacheTail (s0.sp + 16#64) spans.length by
          simpa using rawScanCachePost_descriptors (s0.sp + 16#64) input 0 spans (by omega)]
        simpa [rawScanCacheTail] using rawScanCachePost_forget (s0.sp + 16#64) input 0 spans
      exact Entails.trans (by sep_entail) (sepConj_mono_left hcache)

/-- Large-count normal continuation: actual malloc return, all second-pass
iterations, and the shared output-request entry. The whole borrowed input,
including the ignored outside suffix, is retained. -/
theorem raw_large_temporary [RlpRawPlaced] (s0 : State) (bytes : List UInt8)
    (input data out : BitVec 64) (off len : Nat) (spans : List (Nat × Nat))
    (hs : rawItemSpans len off ((bytes.drop off).take len) = .ok spans)
    (hbound : off + len ≤ bytes.length) (hlen : 0 < len)
    (hb : bytes.length < 2^64) (hcap : 16 * spans.length < 2^63)
    (hn : data ≠ 0#64) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = input + BitVec.ofNat 64 off)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 spans.length)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 len)
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 bytes.length)
    (hx27 : s0.readReg64 .x27 = input)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base + 1208#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 984#64) s0
      (inputBytes input bytes ∗ ((s0.sp + 8#64) ↦₆₄ out) ∗
        memRegion (s0.readReg64 .x29 - 32#64) 24 ∗ memRegion data (16 * spans.length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x0 = input ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 bytes.length ∧ sf.readReg64 .x2 = out ∧
        sf.readReg64 .x19 = data ∧ sf.readReg64 .x22 = BitVec.ofNat 64 spans.length ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 spans.length ∧
        sf.readReg64 .x29 = s0.readReg64 .x29 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        (inputBytes input bytes ∗ ((s0.sp + 8#64) ↦₆₄ out) ∗
          rawSecondLocals (s0.readReg64 .x29) spans.length spans.length ∗
          ((s0.readReg64 .x29 - 24#64) ↦₆₄ data) ∗ rawSliceDescriptors data input spans)) := by
  have hpay : ((bytes.drop off).take len).length = len := by
    simp only [List.length_take, List.length_drop]; omega
  have hne : (bytes.drop off).take len ≠ [] := by
    intro he; rw [he] at hpay; simp at hpay; omega
  have hborrow := raw_input_split input bytes off len hbound
  refine SepWP.bind_sepPost
    (raw_large_after_malloc s0 data out spans.length hn hx0 hx22 hsp hpc hrun)
    (F := inputBytes input bytes ∗ memRegion data (16 * spans.length)) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  have h8m : sm.readReg64 .x8 = data := hm.2.1
  have h19m : sm.readReg64 .x19 = input + BitVec.ofNat 64 off := by simp_all
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 0 := hm.2.2.2.2.2.2.2.1
  have h24m : sm.readReg64 .x24 = BitVec.ofNat 64 ((bytes.drop off).take len).length := by simp_all
  have h29m : sm.readReg64 .x29 = s0.readReg64 .x29 := by simp_all
  have h15m : sm.readReg64 .x15 = 4294967223#64 := by simp_all
  have h16m : sm.readReg64 .x16 = 4294967287#64 := by simp_all
  refine SepWP.bind_sepPost
    (raw_second_loop ((bytes.drop off).take len) off 0 spans.length spans input data
      (s0.readReg64 .x29) sm hne (by simpa only [hpay] using hs) (by omega)
      (by omega) (by omega) h8m h15m h16m h19m h22m h24m h29m hpcm hrunm)
    (F := inputBytes input (bytes.take off) ∗
      inputBytes (input + BitVec.ofNat 64 (off + len)) ((bytes.drop off).drop len) ∗
      ((s0.sp + 8#64) ↦₆₄ out) ∗ ((s0.readReg64 .x29 - 24#64) ↦₆₄ data)) ?_ ?_
  · rw [hborrow]
    simp only [Nat.mul_zero, BitVec.add_zero]
    sep_entail
  · intro sn hpcn hrunn ⟨hst, h24n, h19n, h22n⟩
    have h29n : sn.readReg64 .x29 = s0.readReg64 .x29 := by
      unfold rawSecondCallerStable at hst; simp_all
    refine SepWP.done_sepPost
      (raw_large_after_scan sn data spans.length (by omega) hpcn hrunn)
      (F := inputBytes input bytes ∗ ((s0.sp + 8#64) ↦₆₄ out) ∗
        ((s0.readReg64 .x29 - 16#64) ↦₆₄ BitVec.ofNat 64 spans.length) ∗
        rawSliceDescriptors data input spans) ?_ ?_ ?_
    · rw [hborrow, h29n]
      simp only [rawSecondLocals, Nat.zero_add, Nat.mul_zero, BitVec.add_zero]
      sep_entail
    · intro sf _ _ hf
      simp only [rawSecondCallerStable, MallocngProcPreserved] at hst hm hf ⊢
      simp_all
    · rw [h29n]
      unfold rawSecondLocals
      sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
