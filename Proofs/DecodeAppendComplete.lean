module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableProtected
public import CaseStudies.AlloyRlp.Proofs.TierCAppendFundingOom
import all Arm64.Trusted.Spec.Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Total-return append correctness at the actual code placement. The local
guarded execution establishes writable protection; exact budgets, no-orphan
intervals and physical conservation exclude every reachable allocator OOM. -/
theorem append_complete_placed [RlpTierCHeapPlaced] (ctx : HeapContext)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog tchPl11.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl {ctx with iface := mallocngIface}
          bytes old data capacity oldConsumed oldError)) := by
  dsimp only
  by_cases hng : (decodeAppendU64 (old.map BitVec.toNat) bytes).values.length ≤ capacity
  · have hc := append_noalloc_placed {ctx with iface := mallocngIface}
      bytes old data capacity oldConsumed oldError hng
    dsimp only at hc
    simpa only [Program.fnAddr_rebase, tchPC11_fnOff_0x0, BitVec.add_zero] using hc
  · apply subroutine_ok_of_steps_outcome
    intro m R s0 hpc hrun hpre hsp _
    have hmem : s0.mem ⊨ (tierCAppendSpec tchMpl {ctx with iface := mallocngIface}
        bytes old data capacity oldConsumed oldError).pre m s0 ∗ R := by
      have hp := hpre
      dsimp only [MultiPlacedLib.withCodeLoaded] at hp
      rw [sepConj_assoc] at hp
      exact Satisfies.drop_mid hp
    have hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem := by
      have hp := Satisfies.of_sep_left hpre
      dsimp only [MultiPlacedLib.withCodeLoaded] at hp
      rw [satisfies_sepConj_pure] at hp
      exact hp.2
    have hfit : TierCFundingResourcesFit ctx (tierCU64DecodeFundingProfile (tierCDecodeSize bytes + 8 * capacity)) s0 := by
      have hp := hmem
      simp only [tierCAppendSpec, tierCHeapCallSpec, sepConj_assoc, satisfies_pure_sepConj] at hp
      exact hp.1.2.2.2.2.2.resolve_left hng
    have hp := hmem
    simp only [tierCAppendSpec, tierCHeapCallSpec, sepConj_assoc, satisfies_pure_sepConj] at hp
    rcases hp with ⟨⟨_, hdom, _, _, _, _⟩, hparts⟩
    have hshape := hparts
    simp only [tierCOwnedVec, List.length_map] at hshape
    have hsvec :
        (((old.map BitVec.toNat).map wordLE).flatten).length = 8 * old.length ∧
        old.length ≤ capacity ∧ data ≠ 0#64 ∧ data.toNat % 8 = 0 ∧
        8 * capacity < 2^63 ∧ data.toNat + 8 * capacity ≤ 2^64 := (extract_pure hshape).1
    obtain ⟨sf, hs, hphys, hkeep, hpn, hout⟩ := append_execution_writable_protected ctx bytes old
      data capacity oldConsumed oldError m R s0 hpc hrun hsp hmem hcl
    refine ⟨sf, hs, ?_⟩
    rcases hout with ⟨hpcf, hspf, hrunf, hcs, hpost⟩ | ⟨_, ho⟩
    · exact Or.inl ⟨⟨hpcf, hspf, hrunf⟩, ⟨hspf, hcs⟩, hpost⟩
    · have hoom : AppendActualNoOrphanOom tchMpl ctx capacity old.length (tierCDecodeSize bytes) s0 sf :=
        by
          rw [satisfies_pure_sepConj] at ho
          exact ho.1
      exact False.elim (append_noOrphan_funding_oom_false ctx capacity old.length (tierCDecodeSize bytes)
        s0 sf hdom.2.1 hdom.2.2 hsvec.2.1 hfit hphys hpn hs.keepsFrozen (by
          intro a p hp hn hw hrw
          have he := hkeep a p hp hn hw
          exact False.elim (hn (Option.some.inj (he.symm.trans hrw)))) hoom)


/-- All inputs and all actual Tier C placements, against the unchanged
reviewed append contract and the real allocator interface. -/
theorem append_complete (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (appendAllocatorHeapPlacement mpl))
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_append_u64"
      (fun mpl => tierCAppendSpec mpl {ctx with iface := mallocngIface}
        bytes old data capacity oldConsumed oldError) := by
  refine ⟨by decide, 11, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCHeapPlaced := ⟨mpl, hpl⟩
  have ht := append_complete_placed ctx bytes old data capacity oldConsumed oldError
  have hf : alloyRlpTierCHeapMultiLib.fnAddr mpl "rlp_decode_append_u64" = tchPl11.base := by
    have hl : lookupBlockSym "rlp_decode_append_u64" alloyRlpTierCHeapMultiLib.blocks = some (11, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hl, BitVec.add_zero]
    rfl
  rw [hf]
  exact ht

end CaseStudies.AlloyRlp.Proofs
