module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeWide
public import CaseStudies.AlloyRlp.Proofs.TierCHeapMemcpyOwned

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete long-integer item, for every payload width, with the real stock
memcpy and exact canonical bytes. Capacity fit is the internal no-growth loop
invariant. No allocation or public wire-shape premise is introduced. -/
theorem tierCVecU64_encode_item_wide [RlpTierCHeapPlaced] (s0 : State)
    (v : BitVec 64) (p endPtr data : BitVec 64) (capacity used : Nat) (last : Bool)
    (hs : 128 ≤ v.toNat) (hcap : capacity < 2^64)
    (hfit : used + u64Length v.toNat ≤ capacity) (hlast : (p + 8#64 == endPtr) = last)
    (hpc : s0.pc = nestedPl14.base + 624#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 48#64)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 used)
    (hx23 : s0.readReg64 .x23 = endPtr)
    (hx26 : s0.readReg64 .x26 = 8#64) (hx27 : s0.readReg64 .x27 = s0.sp + 40#64)
    (hx28 : s0.readReg64 .x28 = p)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none))
      (nestedPl14.base + (if last then 360#64 else 624#64)) s0
      ((p ↦₆₄ v) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((s0.sp + 24#64) ↦₆₄ data) ∗ ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 used) ∗
        memRegion (s0.sp + 40#64) 8 ∗ memRegion (data + BitVec.ofNat 64 used) (u64Length v.toNat))
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x28 = p + 8#64 ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (used + u64Length v.toNat) ∧ wordEncodeItemStable s0 sf)
        ((p ↦₆₄ v) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.sp + 24#64) ↦₆₄ data) ∗
          ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (used + u64Length v.toNat)) ∗
          memRegion (s0.sp + 40#64) 8 ∗
          pointsToBytes (data + BitVec.ofNat 64 used) ((encodeU64 v.toNat).map UInt8.toBitVec))) := by
  let k := 7 - v.toNat.log2 / 8
  have hlog : v.toNat.log2 < 64 := (Nat.log2_lt (by omega)).2 v.isLt
  have hk : k ≤ 7 := by dsimp only [k]; omega
  have hwidth : v.toNat.log2 / 8 + 1 = 8 - k := by dsimp only [k]; omega
  have hlen : u64Length v.toNat = 1 + (8 - k) := by
    rw [u64Length_long v hs]
    omega
  have haddr : data + BitVec.ofNat 64 used + 1#64 = data + BitVec.ofNat 64 (used + 1) := by bv_arith
  have hsrclen : (unpack64 (rev64 v)).length = 8 := rfl
  have hdl : ((unpack64 (rev64 v)).drop k).length = 8 - k := by rw [List.length_drop, hsrclen]
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_encode_item_wide_request s0 v p data capacity used hs hcap hfit
      hpc hrun hsp hfp hx22 hx26 hx27 hx28)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x0 = data + BitVec.ofNat 64 (used + 1) ∧
        sm.readReg64 .x1 = s0.sp + 40#64 + BitVec.ofNat 64 k ∧
        sm.readReg64 .x2 = BitVec.ofNat 64 (8 - k) ∧ sm.readReg64 .lr = nestedPl14.base + 808#64 ∧
        sm.readReg64 .x28 = p + 8#64 ∧ sm.readReg64 .x21 = BitVec.ofNat 64 (8 - k) ∧
        sm.readReg64 .x22 = BitVec.ofNat 64 (used + 1) ∧
        sm.readReg64 .x24 = BitVec.ofNat 64 k ∧ wordEncodeItemStable s0 sm)
        ((p ↦₆₄ v) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.sp + 24#64) ↦₆₄ data) ∗ ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (used + 1)) ∗
          ((s0.sp + 40#64) ↦₆₄ rev64 v) ∗
          ((data + BitVec.ofNat 64 used) ↦₈ (128#8 + BitVec.ofNat 8 (8 - k))))) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 19) hcl
  refine SepWP.bind_sepPost hpref'
    (F := memRegion (data + BitVec.ofNat 64 (used + 1)) (8 - k)) ?_ ?_
  · rw [hlen, memRegion_split (data + BitVec.ofNat 64 used) 1 (8 - k) (by omega), haddr]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hvm, h0m, h1m, h2m, hlrm, h28m, h21m, h22m, _, hstablem⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hcopy := tierCHeap_memcpy_call
      (nestedPC14.rebase nestedPl14.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
      sm (data + BitVec.ofNat 64 (used + 1)) (s0.sp + 40#64 + BitVec.ofNat 64 k)
      ((unpack64 (rev64 v)).drop k) (by rw [hdl]; omega) hpcm hrunm
      (by simpa only [State.spAligned, hstablem.1] using hsp) h0m h1m
      (by simpa only [hdl] using h2m) hclm
    rw [hlrm] at hcopy
    have hsource := pointsToBytes_take_drop (s0.sp + 40#64) k (unpack64 (rev64 v))
      (by rw [hsrclen]; omega)
    wp_conv_pre => rw [pointsTo64_eq_pointsToBytes (s0.sp + 40#64) (rev64 v), hsource]
    refine SepWP.bind_sepPost hcopy
      (F := (p ↦₆₄ v) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((s0.sp + 24#64) ↦₆₄ data) ∗ ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (used + 1)) ∗
        pointsToBytes (s0.sp + 40#64) ((unpack64 (rev64 v)).take k) ∗
        ((data + BitVec.ofNat 64 used) ↦₈ (128#8 + BitVec.ofNat 8 (8 - k)))) ?_ ?_
    · rw [hdl]
      sep_entail
    · intro sn hpcn hrunn hn
      rcases hn with ⟨hvn, _, hspn, hcsn, _, hprocn⟩
      have h21n : sn.readReg64 .x21 = BitVec.ofNat 64 (8 - k) := hcsn.2.2.1.trans h21m
      have h22n : sn.readReg64 .x22 = BitVec.ofNat 64 (used + 1) := hcsn.2.2.2.1.trans h22m
      have h23n : sn.readReg64 .x23 = endPtr := by
        unfold CalleeSavedPreserved wordEncodeItemStable at *
        simp_all
      have h28n : sn.readReg64 .x28 = p + 8#64 := by unfold CalleeSavedPreserved at *; simp_all
      have hstablen : wordEncodeItemStable s0 sn := by
        unfold wordEncodeItemStable CalleeSavedPreserved MallocngProcPreserved at *
        simp_all
      have hspn0 : sn.sp = s0.sp := hspn.trans hstablem.1
      have htail := SepWP.lift_noSyscalls
        (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
        (pure_tierCVecU64_encode_item_wide_finish sn (p + 8#64) endPtr (used + 1) (8 - k) last
          hlast hpcn hrunn (by simpa only [State.spAligned, hspn0] using hsp) h21n h22n h23n h28n)
      have htail' : SepWP _ _ _ _
          (sepPost (fun sf => ProofLib.NonSyscallPreserved sn sf ∧ sf.readReg64 .x28 = p + 8#64 ∧
            sf.readReg64 .x22 = BitVec.ofNat 64 (used + 1 + (8 - k)) ∧ wordEncodeItemStable sn sf)
            ((sn.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (used + 1 + (8 - k)))) :=
        SepWP.mono htail (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
      refine SepWP.done_sepPost htail'
        (F := (p ↦₆₄ v) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.sp + 24#64) ↦₆₄ data) ∗
          pointsToBytes (data + BitVec.ofNat 64 (used + 1)) ((unpack64 (rev64 v)).drop k) ∗
          pointsToBytes (s0.sp + 40#64 + BitVec.ofNat 64 k) ((unpack64 (rev64 v)).drop k) ∗
          pointsToBytes (s0.sp + 40#64) ((unpack64 (rev64 v)).take k) ∗
          ((data + BitVec.ofNat 64 used) ↦₈ (128#8 + BitVec.ofNat 8 (8 - k)))) ?_ ?_ ?_
      · rw [hspn0]
        sep_entail
      · intro sf _ _ hf
        rcases hf with ⟨hvf, h28f, h22f, hstablef⟩
        have heq : used + 1 + (8 - k) = used + u64Length v.toNat := by rw [hlen]; omega
        refine ⟨hvm.trans (hvn.trans hvf), h28f, by simpa only [heq] using h22f, ?_⟩
        unfold wordEncodeItemStable MallocngProcPreserved at *
        simp_all
      · have hout : pointsToBytes (data + BitVec.ofNat 64 used) ((encodeU64 v.toNat).map UInt8.toBitVec) =
            ((data + BitVec.ofNat 64 used) ↦₈ (128#8 + BitVec.ofNat 8 (8 - k))) ∗
              pointsToBytes (data + BitVec.ofNat 64 (used + 1)) ((unpack64 (rev64 v)).drop k) := by
          rw [encodeU64_long_bytes v hs, hwidth, pointsToBytes_cons, haddr]
          congr 2
          bv_arith
        have hscratch : pointsToBytes (s0.sp + 40#64) ((unpack64 (rev64 v)).take k) ∗
            pointsToBytes (s0.sp + 40#64 + BitVec.ofNat 64 k) ((unpack64 (rev64 v)).drop k) ⊢
              memRegion (s0.sp + 40#64) 8 := by
          rw [← hsource]
          exact pointsToBytes_entails_memRegion _ _
        rw [hspn0, hlen, hout]
        have heq : used + 1 + (8 - k) = used + (1 + (8 - k)) := by omega
        rw [heq]
        refine Entails.trans ?_ (Entails.trans (sepConj_mono_right
          (P := ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (used + (1 + (8 - k)))) ∗
            (p ↦₆₄ v) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
            ((s0.sp + 24#64) ↦₆₄ data) ∗
            ((data + BitVec.ofNat 64 used) ↦₈ (128#8 + BitVec.ofNat 8 (8 - k))) ∗
            pointsToBytes (data + BitVec.ofNat 64 (used + 1)) ((unpack64 (rev64 v)).drop k)) hscratch)
          (by sep_entail))
        sep_entail

end CaseStudies.AlloyRlp.Proofs
