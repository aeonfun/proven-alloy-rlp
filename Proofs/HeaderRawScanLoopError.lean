module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanLoop
public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem raw_scan_slot_forget (s0 : State) (count size : Nat) :
    rawScanSlotPost s0 count size ⊢ rawScanSlot s0 count := by
  by_cases hc : count < 32
  · simp only [rawScanSlotPost, rawScanSlot, hc, ↓reduceIte]
    rw [memRegion_split (s0.readReg64 .x10 + BitVec.ofNat 64 (16 * count)) 8 8 (by decide)]
    exact sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _)
  · simp only [rawScanSlotPost, rawScanSlot, hc, ↓reduceIte]
    exact Entails.refl _

/-- A malformed child after arbitrarily many valid shallow children reaches
its exact shared rejection entry and returns ownership of the entire cache. -/
theorem raw_scan_loop_error [RlpRawPlaced] (bytes : List UInt8) (offset count : Nat)
    (e : RlpError) (input cache : BitVec 64) (s0 : State)
    (hne : bytes ≠ [])
    (hs : rawItemSpans bytes.length offset bytes = .error (.header e))
    (hb : count + bytes.length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx10 : s0.readReg64 .x10 = cache)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hx13 : s0.readReg64 .x13 = input + BitVec.ofNat 64 offset)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 count)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + rawScanErrorPC e)
      s0 (inputBytes (input + BitVec.ofNat 64 offset) bytes ∗ rawScanCacheTail cache count)
      (sepPost (rawScanCallerStable s0)
        (inputBytes (input + BitVec.ofNat 64 offset) bytes ∗ rawScanCacheTail cache count)) := by
  induction bytes using (measure List.length).wf.induction generalizing offset count s0 with
  | h bytes ih =>
    cases bytes with
    | nil => contradiction
    | cons first tail =>
      rw [spans_cons] at hs
      cases hd : decodeHeader (first :: tail) with
      | error err =>
        have he : e = err := by
          simpa only [hd, Except.mapError, Except.bind, Bind.bind, Except.error.injEq,
            DecodeError.header.injEq] using hs.symm
        subst err
        have hreject : SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
            (rawPl16.base + rawScanErrorPC e) s0 (inputBytes (s0.readReg64 .x13) (first :: tail))
            (sepPost (rawScanCallerStable s0) (inputBytes (s0.readReg64 .x13) (first :: tail))) := by
          refine SepWP.mono (raw_scan_error s0 first tail e hd (by omega) hx8 hx11 hx12 hpc hrun) ?_
          intro sf Q _ _ ⟨hst, hQ⟩
          exact ⟨rawScanStable_caller hst, hQ⟩
        exact SepWP.done_sepPost hreject (F := rawScanCacheTail cache count)
          (by rw [hx13]; exact Entails.refl _) (by intro _ _ _ h; exact h)
          (by rw [hx13]; exact Entails.refl _)
      | ok result =>
        rcases result with ⟨header, off⟩
        let size := off + header.payloadLength
        let rest := (first :: tail).drop size
        have hsize : off + header.payloadLength = size := rfl
        have hrestEq : (first :: tail).drop size = rest := rfl
        have hp := header_progress (first :: tail) header off hd
        have hsizele : size ≤ (first :: tail).length := hp.2
        have hrlen : rest.length = (first :: tail).length - size := by simp [rest]
        have ht : rawItemSpans rest.length (offset + size) rest = .error (.header e) := by
          cases ht : rawItemSpans rest.length (offset + size) rest with
          | error err =>
            have he : err = .header e := by
              simpa only [hd, Except.mapError, Except.bind, Bind.bind, hsize, hrestEq,
                ht, Except.error.injEq] using hs
            simpa only [he] using ht
          | ok spans => simp [hd, Except.mapError, Except.bind, Bind.bind, hsize, hrestEq, ht] at hs
        have hrest : rest ≠ [] := by
          intro hz; simp [hz, rawItemSpans] at ht
        have hnonzero : (first :: tail).length ≠ size := by
          intro hz; apply hrest; apply List.eq_nil_of_length_eq_zero; omega
        have hitem := raw_scan_item s0 first tail header off count hd (by omega)
          (by simp only [List.length_cons] at *; omega) hx8 hx11 hx12 hx22 hsp hpc hrun
        wp_conv_pre => rw [raw_scan_cache_split cache count]
        refine SepWP.bind_sepPost hitem
          (F := rawScanCacheTail cache (count + 1)) ?_ ?_
        · simp only [rawScanSlot, hx13, hx10]; sep_entail
        · intro sm hpcm hrunm ⟨hst, h8m, h13m, h22m⟩
          have h10m : sm.readReg64 .x10 = cache := by unfold rawScanCallerStable at hst; simp_all
          have h11m : sm.readReg64 .x11 = 4294967223#64 := by unfold rawScanCallerStable at hst; simp_all
          have h12m : sm.readReg64 .x12 = 4294967287#64 := by unfold rawScanCallerStable at hst; simp_all
          have hspm : (sm.sp &&& 15#64 == 0#64) = true := by unfold rawScanCallerStable at hst; simp_all
          have hptr : s0.readReg64 .x13 + BitVec.ofNat 64 size =
              input + BitVec.ofNat 64 (offset + size) := by rw [hx13]; bv_arith
          simp only [hsize, hnonzero, ↓reduceIte] at hpcm
          have hprefix : (first :: tail).take size ++ rest = first :: tail := by
            exact List.take_append_drop size (first :: tail)
          have hsplit : inputBytes (s0.readReg64 .x13) (first :: tail) =
              inputBytes (s0.readReg64 .x13) ((first :: tail).take size) ∗
              inputBytes (input + BitVec.ofNat 64 (offset + size)) rest := by
            conv => lhs; rw [← hprefix]
            simp only [inputBytes, List.map_append, pointsToBytesRO_append, List.length_map,
              List.length_take, Nat.min_eq_left hsizele, hptr]
          refine SepWP.done_sepPost
            (ih rest (by change rest.length < (first :: tail).length; omega) (offset + size) (count + 1)
              sm hrest ht (by omega) (by simpa only [hsize, hrlen] using h8m)
              h10m h11m h12m (by simpa only [hsize, hptr] using h13m) h22m hspm hpcm hrunm)
            (F := inputBytes (s0.readReg64 .x13) ((first :: tail).take size) ∗ rawScanSlotPost s0 count size)
            (by rw [hsplit]; sep_entail)
            (by intro sf _ _ hsf; exact rawScanCallerStable_trans hst hsf) ?_
          rw [← hx13, hsplit, raw_scan_cache_split cache count]
          have hforget := raw_scan_slot_forget s0 count size
          simp only [rawScanSlot, hx10] at hforget
          exact Entails.trans (by sep_entail) (sepConj_mono_right (sepConj_mono_left hforget))

end CaseStudies.AlloyRlp.Proofs.Raw
