module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendItemError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every actual malformed scalar returns its correct Rust ordinal through
the complete callee ABI. It preserves the current external RawVec; the real
wrapper performs any needed final free. No vector allocation is assumed here. -/
theorem pure_tierCVecU64_append_item_error_return [RlpTierCHeapPlaced] (entry s0 : State)
    (first : UInt8) (tail : List UInt8) (vec p data out : BitVec 64) (capacity length : Nat)
    (e : DecodeError) (he : decodeUInt 8 (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hsps : 32 ≤ s0.sp.toNat)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((tierCU64AppendLocals s0.sp vec p data capacity length (first :: tail).length ∗ inputBytes p (first :: tail) ∗
        memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32) ∗
        memRegion s0.sp 8 ∗ tierCU64AppendSaved s0.sp entry ∗ memRegion out 24)
      (fun sf Q => sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ index : Nat, index < 8 ∧ scalarErrorCode index = e.code ∧
        (Q ⊢ memRegion s0.sp 112 ∗ inputBytes p (first :: tail) ∗
          (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          (out ↦₆₄ BitVec.ofNat 64 index) ∗ memRegion (out + 8#64) 16 ∗
          memRegion (s0.sp - 32#64) 32)) := by
  have hp := pure_tierCVecU64_append_item_error s0 first tail vec p data capacity length e he hb hfit hsps
    hpc hrun hsp hx8 hx19 hcl
  refine SepWP.bind_sepPost hp
    (F := memRegion s0.sp 8 ∗ tierCU64AppendSaved s0.sp entry ∗ memRegion out 24) (Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨⟨index, hi, hcode, h19m⟩, hspm, h0m, h24m, h25m, h26m, h27m, h28m, hvm, hprocm⟩
  have ht := pure_tierCVecU64_append_error_return entry sm out (BitVec.ofNat 64 index) hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) (h0m.trans hx0) h19m
    (h24m.trans hx24) (h25m.trans hx25) (h26m.trans hx26) (h27m.trans hx27) (h28m.trans hx28) (hvm.trans hv)
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht
    (F := inputBytes p (first :: tail) ∗
      (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
      ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗ memRegion (s0.sp - 32#64) 32))) ?_
  · rw [memRegion_split sm.sp 8 40 (by decide), hspm]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hspf, hcsf, hprocf⟩, hR⟩
    refine ⟨by simpa only [hspm] using hspf, hcsf, ?_, index, hi, hcode, Entails.trans hR ?_⟩
    · unfold MallocngProcPreserved at *; simp_all
    · rw [hspm]; sep_entail

/-- Standard syscall semantics with exact VM preservation for the real
wrapper's allocator environment and every current vector allocation. -/
theorem tierCVecU64_append_item_error_return [RlpTierCHeapPlaced] (entry s0 : State)
    (first : UInt8) (tail : List UInt8) (vec p data out : BitVec 64) (capacity length : Nat)
    (e : DecodeError) (he : decodeUInt 8 (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hsps : 32 ≤ s0.sp.toNat)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((tierCU64AppendLocals s0.sp vec p data capacity length (first :: tail).length ∗ inputBytes p (first :: tail) ∗
        memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32) ∗
        memRegion s0.sp 8 ∗ tierCU64AppendSaved s0.sp entry ∗ memRegion out 24)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧ sf.sp = s0.sp + 112#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ index : Nat, index < 8 ∧ scalarErrorCode index = e.code ∧
        (Q ⊢ memRegion s0.sp 112 ∗ inputBytes p (first :: tail) ∗
          (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          (out ↦₆₄ BitVec.ofNat 64 index) ∗ memRegion (out + 8#64) 16 ∗
          memRegion (s0.sp - 32#64) 32)) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_tierCVecU64_append_item_error_return entry s0 first tail vec p data out capacity length e he hb hfit hsps
    hpc hrun hsp hx0 hx8 hx19 hx24 hx25 hx26 hx27 hx28 hv hcl

end CaseStudies.AlloyRlp.Proofs
