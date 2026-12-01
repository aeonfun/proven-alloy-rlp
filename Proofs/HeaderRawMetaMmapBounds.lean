module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaMmap
public import VerifiedLibraries.Mallocng.Proofs.InternalPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- The machine's masked variable shift and 64-bit multiplication equal
the exact natural reservation length under the proved metadata-state bound.
Both wraparound obligations are discharged here. -/
theorem raw_meta_reserve_word (shift : BitVec 64) (hshift : shift.toNat ≤ 35) :
    (4096#64 * (2#64 <<< (shift.toNat % 64))).toNat =
      4096 * 2 ^ (shift.toNat + 1) := by
  have hpow : 2 ^ (shift.toNat + 1) ≤ 2 ^ 36 :=
    Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  have hs : (2#64 <<< (shift.toNat % 64)) = BitVec.ofNat 64 (2 ^ (shift.toNat + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : shift.toNat < 64), Nat.shiftLeft_eq]
    have hp : 2 * 2 ^ shift.toNat = 2 ^ (shift.toNat + 1) := by
      rw [Nat.pow_succ]
      omega
    rw [hp]
  rw [hs, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Under the actual inflight metadata invariant, a reserve request has an
exact positive, page-aligned length, fits the address width and the malloc
call's metadata byte envelope. These are proved allocator-state facts. -/
theorem raw_meta_reserve_envelope
    {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost peakCount : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hfree : st.freeMetas = [])
    (hbump : st.bumpMetas = []) (havail : st.availMetaPages = [])
    (hcount : totalLiveCount st ≤ peakCount) :
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    (4096#64 * (2#64 <<< (st.ctx.metaAllocShift.toNat % 64))).toNat = len ∧
      8192 ≤ len ∧ len ≤ 2^48 ∧ 4096 ∣ len ∧
      len + 4096 ≤ allocMetaPlacedByteBound peakCount := by
  obtain ⟨hm, hge, hle, hdvd, hbound⟩ :=
    metaAreas_mmap_bytes_le_allocMetaPlacedByteBound hwf hinflight hfree hbump havail hcount
  exact ⟨raw_meta_reserve_word st.ctx.metaAllocShift hm, hge, hle, hdvd, hbound⟩

/-- Compose the real reserve request, wrapper/SVC/helper and RET using the
allocator invariant's derived length. No request-fit or allocation-success
hypothesis is assumed at this local call boundary. -/
theorem raw_meta_mmap_reserve_state_complete [RlpRawPlaced] (s0 : State)
    (ctx tp : BitVec 64) (errnoVal : BitVec 32)
    {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost peakCount : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hfree : st.freeMetas = [])
    (hbump : st.bumpMetas = []) (havail : st.availMetaPages = [])
    (hcount : totalLiveCount st ≤ peakCount)
    (hpc : s0.pc = rawPl25.base + 332#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x23 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (htwo : s0.readReg64 .x22 = 2#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 368#64) s0
      (((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗ stackFrame s0 64 ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal))
      (fun sf Q => sf.sp = s0.sp ∧ physPlusRw sf = physPlusRw s0 ∧
        (Q ⊢ (rawAllocatorMmapReserveSpec tp errnoVal len).post () s0 sf ∗
          ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift)))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0⌝ ∗
        (rawAllocatorMmapReserveSpec tp errnoVal len).onOom () s0 sf) := by
  obtain ⟨hlen, hge, hle, _, _⟩ :=
    raw_meta_reserve_envelope hwf hinflight hfree hbump havail hcount
  exact raw_meta_mmap_reserve_complete s0 ctx st.ctx.metaAllocShift tp errnoVal _
    (by omega) (by omega) hlen hpc hrun hsp htp hctx hpage htwo hcl

end CaseStudies.AlloyRlp.Proofs.Raw
