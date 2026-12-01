module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocatorPolicy
public import CaseStudies.AlloyRlp.Proofs.HeaderRawVmPhysical

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem raw_meta_mmap_reserve_target [RlpRawPlaced] :
    rawPl25.base + 364#64 + (rawPl25.ρ "__mmap" - rawPl25.base - 364#64) =
      rawPl33.base := by
  have hl : lookupBlockSym "__mmap" alloyRlpTierCHeapMultiLib.blocks = some (33, 0) := by decide
  have ha : rawPl25.ρ "__mmap" = rawPl33.base := by
    simp [rawPl25, rawPl33, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem raw_meta_mmap_decommit_target [RlpRawPlaced] :
    rawPl25.base + 504#64 + (rawPl25.ρ "__mmap" - rawPl25.base - 504#64) =
      rawPl33.base := by
  have hl : lookupBlockSym "__mmap" alloyRlpTierCHeapMultiLib.blocks = some (33, 0) := by decide
  have ha : rawPl25.ρ "__mmap" = rawPl33.base := by
    simp [rawPl25, rawPl33, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The real metadata reservation request overwrites protection, flags,
offset and descriptor registers. Incoming X0..X5 are unrestricted. -/
theorem raw_meta_mmap_reserve_request [RlpRawPlaced] (s0 : State)
    (ctx shift : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 332#64) (hrun : s0.status = .Running)
    (hctx : s0.readReg64 .x23 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (htwo : s0.readReg64 .x22 = 2#64) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) rawPl33.base s0
      ((ctx + 48#64) ↦₆₄ shift)
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧
        sf.readReg64 .x1 = 4096#64 * (2#64 <<< (shift.toNat % 64)) ∧
        sf.readReg64 .x2 = 0#64 ∧ sf.readReg64 .x3 = 0x22#64 ∧
        sf.readReg32 .x4 = BitVec.allOnes 32 ∧ sf.readReg64 .x5 = 0#64 ∧
        sf.readReg64 .x22 = 2#64 <<< (shift.toNat % 64) ∧
        sf.readReg64 .lr = rawPl25.base + 368#64 ∧
        sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x23 = ctx ∧
        sf.readReg64 .x24 = 4096#64)
        ((ctx + 48#64) ↦₆₄ shift)) := by
  unfold MallocngProcPreserved
  wp_steps
  wp_done

/-- The real fixed-decommit request after successful initial brk growth.
It reads the original guard address and derives PROT_NONE/MAP_FIXED from
instructions; no incoming protection or flags premise is needed. -/
theorem raw_meta_mmap_decommit_request [RlpRawPlaced] (s0 : State)
    (ctx addr newBrk : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 476#64) (hrun : s0.status = .Running)
    (hctx : s0.readReg64 .x1 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (hnew : s0.readReg64 .x22 = newBrk) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) rawPl33.base s0
      ((ctx + 920#64) ↦₆₄ addr)
      (sepPost (fun sf => sf.readReg64 .x0 = addr ∧
        sf.readReg64 .x1 = 4096#64 ∧ sf.readReg64 .x2 = 0#64 ∧
        sf.readReg64 .x3 = 0x32#64 ∧
        sf.readReg32 .x4 = BitVec.allOnes 32 ∧ sf.readReg64 .x5 = 0#64 ∧
        sf.readReg64 .x21 = newBrk - 4096#64 ∧
        sf.readReg64 .lr = rawPl25.base + 508#64 ∧
        sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf)
        ((ctx + 920#64) ↦₆₄ addr)) := by
  unfold MallocngProcPreserved
  wp_steps
  wp_done

/-- Invoke actual anonymous PROT_NONE mmap from the real metadata program,
retaining full wrapper ownership and exact physical potential on both
normal return and the actual no-gap terminal OOM. -/
theorem raw_meta_mmap_reserve_call [RlpRawPlaced] (s0 : State)
    (tp : BitVec 64) (errnoVal : BitVec 32) (rawLen : Nat)
    (hpos : 0 < rawLen) (hmax : rawLen ≤ 2^63 - 2)
    (hpc : s0.pc = rawPl33.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (htp : s0.tpidrEl0 = tp) (hx0 : s0.readReg64 .x0 = 0#64)
    (hx1 : (s0.readReg64 .x1).toNat = rawLen)
    (hx2 : s0.readReg32 .x2 = 0#32) (hx3 : s0.readReg32 .x3 = 0x22#32)
    (hx4 : s0.readReg32 .x4 = BitVec.allOnes 32) (hx5 : s0.readReg64 .x5 = 0#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal))
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        physPlusRw sf = physPlusRw s0 ∧
        (Q ⊢ (rawAllocatorMmapReserveSpec tp errnoVal rawLen).post () s0 sf))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0⌝ ∗
        (rawAllocatorMmapReserveSpec tp errnoVal rawLen).onOom () s0 sf) := by
  have hcall := MultiPlacedLib.subroutine_ok_of_block
    (spec := rawVmPhysicalSpec (rawAllocatorMmapReserveSpec tp errnoVal rawLen))
    (by decide : 33 <
      alloyRlpTierCHeapMultiLib.blocks.length)
    (rawAllocator_mmapReserve_physical_ok tp errnoVal rawLen hpos hmax)
    (P := rawPC25.rebase rawPl25.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec,
      rawAllocatorMmapReserveSpec, hcl, htp, hx0, hx1, hx2, hx3, hx4, hx5,
      sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, rawAllocatorMmapReserveSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, rawAllocatorMmapReserveSpec] at hm
  · intro sf hpcf hrunf hspf hcsf
    simp only [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, sepConj_emp]
    apply SepWP.pure_elim
    intro hphys
    apply SepWP.done hpcf hrunf
    exact ⟨hspf, hcsf, hphys, Entails.refl _⟩
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, sepConj_assoc] using hm


/-- The metadata request at +332, actual mmap BL, full reservation SVC,
syscall-return and RET to +368 compose with original-entry physical
conservation and ownership. The local length facts are the caller's
allocator-state obligations, not restrictions on the decoder's input. -/
theorem raw_meta_mmap_reserve_complete [RlpRawPlaced] (s0 : State)
    (ctx shift tp : BitVec 64) (errnoVal : BitVec 32) (rawLen : Nat)
    (hpos : 0 < rawLen) (hmax : rawLen ≤ 2^63 - 2)
    (hlen : (4096#64 * (2#64 <<< (shift.toNat % 64))).toNat = rawLen)
    (hpc : s0.pc = rawPl25.base + 332#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x23 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (htwo : s0.readReg64 .x22 = 2#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 368#64) s0
      (((ctx + 48#64) ↦₆₄ shift) ∗ stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal))
      (fun sf Q => sf.sp = s0.sp ∧ physPlusRw sf = physPlusRw s0 ∧
        (Q ⊢ (rawAllocatorMmapReserveSpec tp errnoVal rawLen).post () s0 sf ∗
          ((ctx + 48#64) ↦₆₄ shift)))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0⌝ ∗
        (rawAllocatorMmapReserveSpec tp errnoVal rawLen).onOom () s0 sf) := by
  have hreq := raw_meta_mmap_reserve_request s0 ctx shift hpc hrun hctx hpage htwo
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ h => h)) ?_
  intro sm Q hpcm hrunm
    ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, _, hlr, hspm, hmem, hphys, hbrk, hproc, _, _, _⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [sepConj_comm ((ctx + 48#64) ↦₆₄ shift)]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hc : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have heq : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hmem, hphys]
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hcall := raw_meta_mmap_reserve_call sm tp errnoVal rawLen hpos hmax
    hpcm hrunm hspA htpM hx0 (by rw [hx1]; exact hlen)
    (by simp only [State.readReg32, hx2]; rfl)
    (by simp only [State.readReg32, hx3]; rfl) hx4 hx5 hc
  rw [hlr] at hcall
  simp only [stackFrame, hspm] at hcall ⊢
  have hpost (sf : State) :
      (rawAllocatorMmapReserveSpec tp errnoVal rawLen).post () sm sf =
      (rawAllocatorMmapReserveSpec tp errnoVal rawLen).post () s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simp only [rawAllocatorMmapReserveSpec, MallocngProcPreserved,
      hf, ht, hp, hb, ho, hs, ha, hmem, hphys, hbrk, stackFrame, hspm]
  have hoom (sf : State) :
      (⌜physPlusRw sf = physPlusRw sm⌝ ∗
        (rawAllocatorMmapReserveSpec tp errnoVal rawLen).onOom () sm sf) =
      (⌜physPlusRw sf = physPlusRw s0⌝ ∗
        (rawAllocatorMmapReserveSpec tp errnoVal rawLen).onOom () s0 sf) := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simp only [rawAllocatorMmapReserveSpec, hf, ht, ha, hmem, hphys, heq]
  have hcall' := SepWP.mono hcall
    (fun sf T _ _ hp => hp) (by intro sf R hs hm; simpa only [hoom sf] using hm)
  refine heapVecU8_seq_frame hcall' ?_
  intro sf T hpcf hrunf ⟨hspf, _, hphysical, hT⟩
  apply SepWP.done hpcf hrunf
  exact ⟨hspf, hphysical.trans heq,
    by simpa only [hpost sf] using sepConj_mono_left hT⟩


/-- The fixed guard-page decommit call from the real metadata program.
All original bytes, mapping tokens and caller stack are accounted for,
and the exact physical credit is retained through the actual RET. -/
theorem raw_meta_mmap_decommit_call [RlpRawPlaced] (s0 : State)
    (tp addr : BitVec 64) (errnoVal : BitVec 32) (bs : List (BitVec 8))
    (hbs : bs.length = 4096) (hmin : 65536 ≤ addr.toNat)
    (ha : 4096 ∣ addr.toNat) (hfit : addr.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = rawPl33.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hx0 : s0.readReg64 .x0 = addr) (hx1 : s0.readReg64 .x1 = 4096#64)
    (hx2 : s0.readReg32 .x2 = 0#32) (hx3 : s0.readReg32 .x3 = 0x32#32)
    (hx4 : s0.readReg32 .x4 = BitVec.allOnes 32) (hx5 : s0.readReg64 .x5 = 0#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
        (addr ↦ₛ bs) ∗ memMapped addr 4096)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        physPlusRw sf = physPlusRw s0 ∧
        (Q ⊢ (rawAllocatorMmapDecommitSpec tp addr errnoVal bs 4096).post () s0 sf)) := by
  have hcall := MultiPlacedLib.subroutine_ok_of_block
    (spec := rawVmPhysicalSpec (rawAllocatorMmapDecommitSpec tp addr errnoVal bs 4096))
    (by decide : 33 < alloyRlpTierCHeapMultiLib.blocks.length)
    (rawAllocator_mmapDecommit_physical_ok tp addr errnoVal bs 4096
      hbs (by decide) (Nat.dvd_refl _) hmin ha hfit)
    (P := rawPC25.rebase rawPl25.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec,
      rawAllocatorMmapDecommitSpec, hcl, htp, hx0, hx1, hx2, hx3, hx4, hx5,
      sepConj_assoc] using hm
  · intro R sf hs hm
    exact not_satisfies_false_sepConj hm
  · intro R code sf hs hm
    exact not_satisfies_false_sepConj hm
  · intro sf hpcf hrunf hspf hcsf
    simp only [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, sepConj_emp]
    apply SepWP.pure_elim
    intro hphys
    apply SepWP.done hpcf hrunf
    exact ⟨hspf, hcsf, hphys, Entails.refl _⟩
  · intro R sf hs hm
    change sf.mem ⊨ (⌜physPlusRw sf = physPlusRw s0⌝ ∗ ⌜False⌝) ∗ (emp ∗ R) at hm
    rw [sepConj_assoc, satisfies_pure_sepConj] at hm
    exact (not_satisfies_false_sepConj hm.2).elim

/-- Metadata +476 executes the guard-address read and every request
instruction, the actual MAP_FIXED decommit SVC, VM-wait, syscall-return
and RET to +508. Physical accounting is relative to the original entry. -/
theorem raw_meta_mmap_decommit_complete [RlpRawPlaced] (s0 : State)
    (ctx addr newBrk tp : BitVec 64) (errnoVal : BitVec 32) (bs : List (BitVec 8))
    (hbs : bs.length = 4096) (hmin : 65536 ≤ addr.toNat)
    (ha : 4096 ∣ addr.toNat) (hfit : addr.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = rawPl25.base + 476#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x1 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (hnew : s0.readReg64 .x22 = newBrk)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 508#64) s0
      (((ctx + 920#64) ↦₆₄ addr) ∗ stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
        (addr ↦ₛ bs) ∗ memMapped addr 4096)
      (fun sf Q => sf.sp = s0.sp ∧ physPlusRw sf = physPlusRw s0 ∧
        (Q ⊢ (rawAllocatorMmapDecommitSpec tp addr errnoVal bs 4096).post () s0 sf ∗
          ((ctx + 920#64) ↦₆₄ addr))) := by
  have hreq := raw_meta_mmap_decommit_request s0 ctx addr newBrk hpc hrun hctx hpage hnew
  refine heapVecU8_seq_frame hreq ?_
  intro sm Q hpcm hrunm
    ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, _, hlr, hspm, hmem, hphys, hbrk, hproc⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [sepConj_comm ((ctx + 920#64) ↦₆₄ addr)]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hc : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have heq : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hmem, hphys]
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hcall := raw_meta_mmap_decommit_call sm tp addr errnoVal bs hbs hmin ha hfit
    hpcm hrunm hspA htpM hx0 hx1
    (by simp only [State.readReg32, hx2]; rfl)
    (by simp only [State.readReg32, hx3]; rfl) hx4 hx5 hc
  rw [hlr] at hcall
  simp only [stackFrame, hspm] at hcall ⊢
  have hpost (sf : State) :
      (rawAllocatorMmapDecommitSpec tp addr errnoVal bs 4096).post () sm sf =
      (rawAllocatorMmapDecommitSpec tp addr errnoVal bs 4096).post () s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simp only [rawAllocatorMmapDecommitSpec, MallocngProcPreserved,
      hf, ht, hp, hb, ho, hs, ha, hmem, hphys, hbrk, stackFrame, hspm]
  refine heapVecU8_seq_frame hcall ?_
  intro sf T hpcf hrunf ⟨hspf, _, hphysical, hT⟩
  apply SepWP.done hpcf hrunf
  exact ⟨hspf, hphysical.trans heq,
    by simpa only [hpost sf] using sepConj_mono_left hT⟩

end CaseStudies.AlloyRlp.Proofs.Raw
