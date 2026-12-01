module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Caller state retained by the actual auxiliary-vector scanning loop. -/
def rawAuxvScanStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
    sf.readReg64 .x20 = s0.readReg64 .x20 ∧
    sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    sf.readReg64 .x22 = s0.readReg64 .x22 ∧ Cs23Preserved s0 sf ∧
    MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
    sf.physMemAvail = s0.physMemAvail

theorem raw_auxv_scan_stable_refl (s : State) : rawAuxvScanStable s s := by
  simp [rawAuxvScanStable, Cs23Preserved, Cs25Preserved, MallocngProcPreserved]

theorem raw_auxv_scan_stable_trans {s0 sm sf : State}
    (h0 : rawAuxvScanStable s0 sm) (h1 : rawAuxvScanStable sm sf) :
    rawAuxvScanStable s0 sf := by
  rcases h0 with ⟨hsp0, hx0, h200, h210, h220, hcs0, hproc0, hbrk0, hmem0, hphys0⟩
  rcases h1 with ⟨hsp1, hx1, h201, h211, h221, hcs1, hproc1, hbrk1, hmem1, hphys1⟩
  refine ⟨hsp1.trans hsp0, hx1.trans hx0, h201.trans h200, h211.trans h210,
    h221.trans h220, ?_, procPreserved_trans hproc0 hproc1,
    hbrk1.trans hbrk0, hmem1.trans hmem0, hphys1.trans hphys0⟩
  rcases hcs0 with ⟨h23, h24, h25, h26, h27, h28, hv⟩
  rcases hcs1 with ⟨g23, g24, g25, g26, g27, g28, gv⟩
  exact ⟨g23.trans h23, g24.trans h24, g25.trans h25, g26.trans h26,
    g27.trans h27, g28.trans h28, gv.trans hv⟩

theorem raw_auxv_scan_resources {s0 sf : State} (h : rawAuxvScanStable s0 sf) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hm, hp⟩
  rw [hm, show physPlusRw sf = physPlusRw s0 by simp [physPlusRw, hm, hp]]
  exact ⟨rfl, heapRwUpgrade_of_perm _ _ [] (fun _ => rfl)⟩

/-- Skip one ordinary auxiliary-vector tag over the real Tier C load,
comparison, branches and index increment. Neither the entry flags nor the
temporary X1 register is constrained. -/
theorem raw_meta_auxv_skip_one [RlpRawPlaced] (s0 : State)
    (ptr : BitVec 64) (idx : Nat) (tag : BitVec 64)
    (hTag0 : tag ≠ 0#64) (hTag25 : tag ≠ 25#64)
    (hpc : s0.pc = rawPl25.base + 172#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = ptr)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (16 * idx)) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 172#64) s0
      ((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄ tag)
      (sepPost (fun sf => rawAuxvScanStable s0 sf ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (16 * (idx + 1)))
        ((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄ tag)) := by
  have hn0 : (tag == 0#64) = false := beq_false_of_ne hTag0
  have hn25 : (tag + ~~~25#64 + 1#64 == 0#64) = false :=
    beq_false_of_ne fun h => hTag25 (by bv_arith)
  have hnext : BitVec.ofNat 64 (16 * idx) + 16#64 =
      BitVec.ofNat 64 (16 * (idx + 1)) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add, show 16 * idx + 16 = 16 * (idx + 1) by omega]
  unfold rawAuxvScanStable Cs23Preserved MallocngProcPreserved
  iterate 5 wp_step
  wp_done

/-- Execute every ordinary tag in a prefix or suffix of the auxiliary
vector, retaining the exact borrowed words and arbitrary caller frame.
There is no bound on the number of entries and no initialized-context
assumption. -/
theorem raw_meta_auxv_scan [RlpRawPlaced]
    (entries : List (BitVec 64 × BitVec 64))
    (hTags : ∀ e ∈ entries, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (s0 : State) (ptr : BitVec 64) (idx : Nat)
    (hpc : s0.pc = rawPl25.base + 172#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = ptr)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (16 * idx)) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 172#64) s0
      ((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄*
        (entries.flatMap fun (tag, value) => [tag, value]))
      (sepPost (fun sf => rawAuxvScanStable s0 sf ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (16 * (idx + entries.length)))
        ((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄*
          (entries.flatMap fun (tag, value) => [tag, value]))) := by
  induction entries generalizing s0 idx with
  | nil =>
    apply SepWP.done hpc hrun
    exact ⟨⟨raw_auxv_scan_stable_refl s0, by simpa using hx19⟩, Entails.refl _⟩
  | cons entry rest ih =>
    rcases entry with ⟨tag, value⟩
    have ht := hTags (tag, value) (by simp)
    have hnext : ptr + BitVec.ofNat 64 (16 * idx) + 8#64 + 8#64 =
        ptr + BitVec.ofNat 64 (16 * (idx + 1)) := by
      rw [show ptr + BitVec.ofNat 64 (16 * idx) + 8#64 + 8#64 =
          ptr + (BitVec.ofNat 64 (16 * idx) + BitVec.ofNat 64 16) by bv_arith,
        ← BitVec.ofNat_add, show 16 * idx + 16 = 16 * (idx + 1) by omega]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      pointsToWords64_cons, hnext]
    refine heapVecU8_seq_frame
      (raw_meta_auxv_skip_one s0 ptr idx tag ht.1 ht.2 hpc hrun hx0 hx19) ?_
    intro sm Q hpcm hrunm ⟨⟨hstable, hidx⟩, hQ⟩
    apply SepWP.weaken_pre (sepConj_mono_left hQ)
    have hrec := ih (fun e he => hTags e (by simp [he])) sm (idx + 1) hpcm hrunm
      (hstable.2.1.trans hx0) hidx
    have hframe :
        ((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄ tag) ∗
          (((ptr + BitVec.ofNat 64 (16 * idx) + 8#64) ↦₆₄ value) ∗
            ((ptr + BitVec.ofNat 64 (16 * (idx + 1))) ↦₆₄*
              (rest.flatMap fun (tag, value) => [tag, value]))) =
        ((ptr + BitVec.ofNat 64 (16 * (idx + 1))) ↦₆₄*
            (rest.flatMap fun (tag, value) => [tag, value])) ∗
          (((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄ tag) ∗
            ((ptr + BitVec.ofNat 64 (16 * idx) + 8#64) ↦₆₄ value)) := by sep_frame
    rw [hframe]
    refine heapVecU8_seq_frame hrec ?_
    intro sf Qf hpcf hrunf ⟨⟨hstableF, hidxF⟩, hQf⟩
    apply SepWP.done hpcf hrunf
    refine ⟨⟨raw_auxv_scan_stable_trans hstable hstableF, ?_⟩, ?_⟩
    · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hidxF
    · exact Entails.trans (sepConj_mono_left hQf) (by sep_frame)

end CaseStudies.AlloyRlp.Proofs.Raw
