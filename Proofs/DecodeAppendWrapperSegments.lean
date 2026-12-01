module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWrapperPure
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendReturnPayload
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWrapper
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/- Ordinary kernel-checked reinstantiations of the same wrapper instructions. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let names := ["appendWrapper_enter", "appendWrapper_return", "appendWrapper_dispatch_error", "appendWrapper_dispatch_success"]
  let pairs := names.map fun n => (ns ++ Name.mkSimple n, ns ++ Name.mkSimple (n ++ "_pure"))
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``tchPC11 then some (.const ``tchPurePC11 us)
      else if let some (_, target) := pairs.find? (fun p => p.1 == n) then some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "tchPC11_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "tchPC11_" "tchPurePC11_")) us)
      else none
    | _ => none
  for (source, target) in pairs do
    let .thmInfo ci ← getConstInfo source | throwError "expected a checked theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

theorem appendWrapper_locals_forget (sp remaining tag : BitVec 64) :
    memRegion (sp + 24#64) 8 ∗ ((sp + 32#64) ↦₆₄ remaining) ∗
      ((sp + 40#64) ↦₆₄ tag) ∗ memRegion (sp + 48#64) 16 ⊢ memRegion (sp + 24#64) 40 := by
  have h32 : sp + 24#64 + 8#64 = sp + 32#64 := by bv_arith
  have h40 : sp + 32#64 + 8#64 = sp + 40#64 := by bv_arith
  have h48 : sp + 40#64 + 8#64 = sp + 48#64 := by bv_arith
  rw [memRegion_split (sp + 24#64) 8 32 (by decide), h32,
    memRegion_split (sp + 32#64) 8 24 (by decide), h40,
    memRegion_split (sp + 40#64) 8 16 (by decide), h48]
  exact sepConj_mono_right (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono_left (pointsTo64_entails_memRegion _ _)))

/-- Complete actual table dispatch, result stores and wrapper RET, for both
success and every child error tag, with arbitrary grown vector data/capacity. -/
theorem appendWrapper_payload_tail_pure [RlpTierCHeapPlaced] (entry s0 : State)
    (out data : BitVec 64) (capacity length total remaining tag : Nat) (r : AppendResult)
    (hr : remaining ≤ total) (hb : total < 2^64) (htag : AppendReturnTag r tag)
    (hpc : s0.pc = tchPl11.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 total)
    (hcs : ∀ reg ∈ ([.x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] : List Reg),
      s0.readReg64 reg = entry.readReg64 reg)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (tchPurePC11.rebase tchPl11.base (fun _ => none)) (entry.readReg64 .lr) s0
      (appendRawVec s0.sp data capacity length ∗ memRegion (s0.sp + 24#64) 8 ∗
        ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 tag) ∗
        memRegion (s0.sp + 48#64) 16 ∗ appendWrapperSaved s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0)
      (sepPost (fun sf => sf.readReg64 .x0 = BitVec.ofNat 64 r.error ∧ sf.sp = s0.sp + 96#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 96 ∗
          (out ↦₆₄ data) ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((out + 24#64) ↦₆₄ BitVec.ofNat 64 (if r.error = 0 then total - remaining else 0)) ∗
          ((out + 32#64) ↦₆₄ BitVec.ofNat 64 r.error) ∗
          pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0)) := by
  have hdispatch : SepWP (tchPurePC11.rebase tchPl11.base (fun _ => none))
      (tchPl11.base + 216#64) s0
      (((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 tag) ∗
        ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
        pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0)
      (sepPost (fun sf => sf.readReg64 .x0 = BitVec.ofNat 64 r.error ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 (if r.error = 0 then total - remaining else 0) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 tag) ∗
          ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
          pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0)) := by
    by_cases he : r.error = 0
    · have ht : tag = 2^64 - 1 := by simpa only [AppendReturnTag, he, ↓reduceIte] using htag
      subst tag
      simpa only [he, ↓reduceIte, show BitVec.ofNat 64 (2^64 - 1) = -1#64 by decide] using
        appendWrapper_dispatch_success_pure s0 total remaining hr hb hpc hrun hsp hfp hx20
    · have ht : tag < 8 ∧ appendWrapperErrorCode tag = r.error := by
        simpa only [AppendReturnTag, he, ↓reduceIte] using htag
      refine SepWP.done_sepPost
        (appendWrapper_dispatch_error_pure s0 tag (by omega) hpc hrun hsp hfp)
        (F := ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 remaining)) (by sep_frame) ?_ ?_
      · intro sf _ _ hf
        simpa only [he, ↓reduceIte, ht.2] using hf
      · sep_frame
  refine SepWP.bind_sepPost hdispatch
    (F := appendRawVec s0.sp data capacity length ∗ memRegion (s0.sp + 24#64) 8 ∗
      memRegion (s0.sp + 48#64) 16 ∗ appendWrapperSaved s0.sp entry ∗ memRegion out 40)
    (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h0m, h8m, hspm, hcsm, hprocm⟩
  have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have h19m := hcsm.readReg64_x19.trans hx19
  have hcsm' : ∀ reg ∈ ([.x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] : List Reg),
      sm.readReg64 reg = entry.readReg64 reg := by
    intro reg hreg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcsm.readReg64_x21.trans (hcs _ (by simp))
    · exact hcsm.readReg64_x22.trans (hcs _ (by simp))
    · exact hcsm.readReg64_x23.trans (hcs _ (by simp))
    · exact hcsm.readReg64_x24.trans (hcs _ (by simp))
    · exact hcsm.readReg64_x25.trans (hcs _ (by simp))
    · exact hcsm.readReg64_x26.trans (hcs _ (by simp))
    · exact hcsm.readReg64_x27.trans (hcs _ (by simp))
    · exact hcsm.readReg64_x28.trans (hcs _ (by simp))
  refine SepWP.done_sepPost
    (appendWrapper_return_pure entry sm out data capacity length
      (if r.error = 0 then total - remaining else 0) r.error hpcm hrunm hspal h0m h8m h19m hcsm'
      (hcsm.vregs.trans hv))
    (F := pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0) ?_ ?_ ?_
  · rw [hspm]
    apply Entails.trans (Q := (memRegion (s0.sp + 24#64) 8 ∗
      ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 tag) ∗
      memRegion (s0.sp + 48#64) 16) ∗
      (appendRawVec s0.sp data capacity length ∗ appendWrapperSaved s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0))
      (by sep_entail)
    apply Entails.trans (sepConj_mono_left (appendWrapper_locals_forget s0.sp _ _))
    sep_entail
  · intro sf _ _ hf
    exact ⟨hf.1, by rw [hf.2.1, hspm], hf.2.2.1, append_proc_trans hprocm hf.2.2.2⟩
  · simp only [hspm]; sep_frame

theorem appendWrapper_enter_full_pure [RlpTierCHeapPlaced] (s0 : State)
    (p out data oldConsumed oldError : BitVec 64) (capacity length total : Nat)
    (hpc : s0.pc = tchPl11.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 total) (hx2 : s0.readReg64 .x2 = out) :
    SepWP (tchPurePC11.rebase tchPl11.base (fun _ => none)) tchPl0.base s0
      ((out ↦₆₄ data) ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
        ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((out + 24#64) ↦₆₄ oldConsumed) ∗ ((out + 32#64) ↦₆₄ oldError) ∗
        memRegion (s0.sp - 96#64) 96)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 96#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
        sf.readReg64 .x0 = s0.sp - 56#64 ∧ sf.readReg64 .x1 = s0.sp - 72#64 ∧
        sf.readReg64 .x2 = s0.sp - 96#64 ∧ sf.readReg64 .x19 = out ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 total ∧
        sf.readReg64 .lr = tchPl11.base + 60#64 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
        sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        ((out ↦₆₄ data) ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((out + 24#64) ↦₆₄ oldConsumed) ∗ ((out + 32#64) ↦₆₄ oldError) ∗
          appendRawVec (s0.sp - 96#64) data capacity length ∗
          ((s0.sp - 72#64) ↦₆₄ p) ∗
          ((s0.sp - 64#64) ↦₆₄ BitVec.ofNat 64 total) ∗
          memRegion (s0.sp - 56#64) 24 ∗ appendWrapperSaved (s0.sp - 96#64) s0)) := by
  simp only [Reg.x0, Reg.x1, Reg.x2] at hx0 hx1 hx2
  have hcall : tchPl11.base + 56#64 +
      (tchPl11.ρ "alloy_rlp::decode::decode_append::<u64>" - tchPl11.base - 56#64) =
        tchPl0.base := by
    have ha := decodeAppend_address 11
    change tchPl11.ρ _ = _ at ha
    rw [ha]; bv_arith
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold appendRawVec appendWrapperSaved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
