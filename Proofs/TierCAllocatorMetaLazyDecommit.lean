module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyCore
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaMmap

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The actual lazy-success MAP_FIXED guard decommit over all original
pending concrete ownership. The8192new bytes and mapping reservation are
split into guard/metadata pages; only the guard is decommitted, with its exact
physical refund. The metadata page, every static/ghost/auxv resource, errno
and full wrapper scratch survive. No allocator premise is used. -/
theorem tierCAllocatorVm_meta_lazy_decommit [RlpTierCHeapPlaced]
    (s0 : State) (γ : GhostName) (st : MallocngSt) (brkStart secret : BitVec 64)
    (errno : BitVec 32)
    (hmin : 65536 ≤ brkStart.toNat) (hal : 4096 ∣ brkStart.toNat)
    (hfit : brkStart.toNat + 8192 ≤ 2^48)
    (hpc : s0.pc = tierCMetaMapPl25.base + 476#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = nestedMpl.ρ "__malloc_context")
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let c := { st.ctx with secret := secret, initDone := 1#32, brk := brkStart }
    SepWP (tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
      (tierCMetaMapPl25.base + 508#64) s0
      (tierCAllocatorMetaPendingCore γ A st c ∗ stackFrame s0 64 ∗
        ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        (brkStart ↦ₛ List.replicate 8192 0#8) ∗ memMapped brkStart 8192)
      (fun sf Q => sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x21 (s0.readReg64 .x22 - s0.readReg64 .x24)) sf ∧
        (Q ⊢ (tierCAllocatorVmMmapDecommitSpec s0.tpidrEl0 brkStart errno
          (List.replicate 4096 0#8) 4096).post () s0 sf ∗
          tierCAllocatorMetaPendingCore γ A st c ∗
          ((brkStart + 4096#64) ↦ₛ List.replicate 4096 0#8) ∗ memMapped (brkStart + 4096#64) 4096)) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let c := { st.ctx with secret := secret, initDone := 1#32, brk := brkStart }
  have hsplit : (brkStart ↦ₛ List.replicate 8192 0#8) =
      (brkStart ↦ₛ List.replicate 4096 0#8) ∗
      ((brkStart + 4096#64) ↦ₛ List.replicate 4096 0#8) := by
    rw [show (8192 : Nat) = 4096 + 4096 by rfl, List.replicate_add, pointsToBytes_append,
      List.length_replicate]
  have hopen := tierCAllocatorMetaPendingCore_brk_open γ A st c
  have hctx : A.ctx = nestedMpl.ρ "__malloc_context" := by
    simp only [A, tierCAllocator_addrs, heapMallocngAddrs, mallocngAddrsOfPlacement]
  have hcall := tierCAllocatorVm_meta_decommit_return s0 brkStart
    (List.replicate 4096 0#8) 4096 errno (by simp) (by decide) (by decide)
    hmin hal (by omega) hpc hrun hsp hcl hx1 (by rw [hx24]; rfl)
  have hf := heapVecU8_frame hcall (F := tierCAllocatorMetaPendingBrkFrame γ A st c ∗
    ((brkStart + 4096#64) ↦ₛ List.replicate 4096 0#8) ∗ memMapped (brkStart + 4096#64) 4096)
  apply SepWP.weaken_pre (sepConj_mono_left hopen)
  refine SepWP.weaken_pre ?_ (SepWP.mono hf ?_ (by wp_close_oom_default))
  · rw [hsplit, memMapped_split brkStart 4096 4096 (by decide), hctx]
    sep_entail
  · intro sf Q _ _ ⟨Qr, ⟨hspf, hcsf, her⟩, heframe⟩
    refine ⟨hspf, hcsf, ?_⟩
    apply Entails.trans heframe
    apply Entails.trans (sepConj_mono_left her)
    apply Entails.trans (Q :=
      (tierCAllocatorVmMmapDecommitSpec s0.tpidrEl0 brkStart errno
        (List.replicate 4096 0#8) 4096).post () s0 sf ∗
      ((((A.ctx + 920#64) ↦₆₄ brkStart) ∗ tierCAllocatorMetaPendingBrkFrame γ A st c) ∗
        ((brkStart + 4096#64) ↦ₛ List.replicate 4096 0#8) ∗ memMapped (brkStart + 4096#64) 4096))
    · rw [hctx]; sep_entail
    · exact sepConj_mono_right (sepConj_mono_left
        (tierCAllocatorMetaPendingCore_brk_close γ A st c brkStart))

end CaseStudies.AlloyRlp.Proofs
