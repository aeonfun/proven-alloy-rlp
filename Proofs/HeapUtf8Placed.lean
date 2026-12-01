/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.HeapPlaced
public import VerifiedLibraries.RustStd.Proofs.Wave2.FromUtf8Step
public import ProofLib.Process.OracleEq

/-!
Local re-placement of the stock UTF-8 proof from RustStd/Proofs/Wave2/FromUtf8Step.
Only AlloyRlp block 64 is loaded here; no other RustStd code block is assumed loaded.
-/

@[expose] public section
set_option autoImplicit false
namespace CaseStudies.AlloyRlp.Proofs.HeapUtf8
open Arm64 Arm64.Obj Arm64.Process ProofLib VerifiedLibraries.RustStd
  ProofLib.ProgramReflection ProofLib.GenPlacedFetches

abbrev coreUtf8CharWidthSym : String := "core:.rodata..Lanon.208"

abbrev fuMpl [RlpHeapPlaced] : MultiPlacement := RlpHeapPlaced.mpl

def fuLib1 : PlacedLib := alloyRlpHeapMultiLib.blockLib 64
def fuPl1 [RlpHeapPlaced] : Placement := alloyRlpHeapMultiLib.blockPlacement RlpHeapPlaced.mpl 64
theorem fuPlaceable1 [RlpHeapPlaced] : fuLib1.Placeable fuPl1 :=
  alloyRlpHeapMultiLib.placeable_blockLib (by decide) RlpHeapPlaced.placeable
def fuPC1 [RlpHeapPlaced] : Program := fuLib1.program fuPl1

def fuProg1 : Program := { code := fuLib1.text.code, symbols := fuLib1.text.symbols }
def fuTree1 : WordTree := word_tree_of% fuProg1
theorem fu1_code_eq : fuLib1.text.code = fuTree1.toBytes := by rfl_kernel
theorem fu1_tree_size : fuTree1.checkSize? = some 156 := by rfl_kernel

section
set_option linter.literalFetch false
gen_placed_fetches fuPC1 fuLib1 fuTree1 fu1_code_eq fu1_tree_size
  via_placement fuPl1 fuPlaceable1 [0x0 → 0x26c]
end

theorem fuBlockNoSvc0_1 : VerifiedLibraries.RustStd.checkBlockNoSvc0 (alloyRlpHeapMultiLib.blockLib 64).text = true := by
  decide

/-! ## Block-Local Pure-Segment Lifting -/

private theorem fu_strip_codeLoaded {prog : Program} {m : Memory} (hL : prog.CodeLoaded m) :
    prog.CodeLoaded (ProofLib.stripExecOutside (ProofLib.progKeep prog) m) := by
  refine Program.CodeLoaded.intro hL.aligned hL.no_wrap fun i hi => ?_
  have hno := hL.no_wrap
  have hsub : prog.base + BitVec.ofNat 64 i - prog.base = BitVec.ofNat 64 i := by bv_omega
  have hkeep : ProofLib.progKeep prog (prog.base + BitVec.ofNat 64 i) = true := by
    unfold ProofLib.progKeep
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true hi
  rw [ProofLib.strip_read8, ProofLib.strip_perm_of_keep hkeep, ProofLib.strip_isLazyFree]
  exact ⟨hL.byte_eq i hi, hL.perm_eq i hi, hL.isLazyFree_eq i hi⟩

private theorem fu_strip_execOnlyIn (prog : Program) (m : Memory) :
    prog.ExecOnlyIn (ProofLib.stripExecOutside (ProofLib.progKeep prog) m) :=
  fun _ hpx => of_decide_eq_true (ProofLib.strip_perm_x_imp hpx).2

private theorem fu_steps_start_running {Q : Program} {s sf : State}
    (h : Steps Q s sf) (hr : sf.status = .Running) : s.status = .Running := by
  cases h with
  | refl => exact hr
  | step h1 _ => cases h1 <;> assumption

private theorem fu_steps_rebase_lift_block {P R_j : Program}
    (hext_blk : ∀ off : Nat, off < R_j.code.length →
      P.externAt? (R_j.base + BitVec.ofNat 64 off) = none)
    (hext_R : ∀ pc, R_j.externAt? pc = none)
    (hall : R_j.allInstrs (fun i => !i.isSvc0) = true)
    {s1' sf' : State} (hsteps : Steps R_j s1' sf') (hrun_f : sf'.status = .Running) :
    ∀ (s1 : State), s1' = ProofLib.stripS (ProofLib.progKeep R_j) s1 → R_j.CodeLoaded s1.mem →
      ∃ sf : State, sf' = ProofLib.stripS (ProofLib.progKeep R_j) sf ∧
        Steps P s1 sf ∧ ProofLib.NonSyscallPreserved s1 sf ∧
        sf.oracle = s1.oracle ∧ sf.symtab = s1.symtab := by
  induction hsteps with
  | refl =>
    intro s1 hs1 _
    exact ⟨s1, hs1, .refl s1, ProofLib.NonSyscallPreserved.refl s1, rfl, rfl⟩
  | @step sa' sb' sc' h1 hrest ih =>
    intro s1 hsa hL1
    have hrb' : sb'.status = .Running := fu_steps_start_running hrest hrun_f
    subst hsa
    cases h1 with
    | halt_unmapped _ _ _ => cases s1; cases hrb'
    | extern _ he _ _ => rw [hext_R] at he; cases he
    | extern_fault _ he _ => rw [hext_R] at he; cases he
    | @exec inst hr1' hfe' =>
      have hr1 : s1.status = .Running := by cases s1; exact hr1'
      have hL1' : R_j.CodeLoaded (ProofLib.stripS (ProofLib.progKeep R_j) s1).mem :=
        fu_strip_codeLoaded hL1
      have hexec' : R_j.ExecOnlyIn (ProofLib.stripS (ProofLib.progKeep R_j) s1).mem :=
        fu_strip_execOnlyIn R_j s1.mem
      have hnsvc0 : inst.isSvc0 = false := by
        simpa using Program.fetchMem_of_allInstrs hall hL1' hexec' _ inst hfe'
      have hfe_P : P.fetchMem s1.mem s1.pc = some inst := by
        have hpc_eq : (ProofLib.stripS (ProofLib.progKeep R_j) s1).pc = s1.pc := by cases s1; rfl
        have hmem_eq : (ProofLib.stripS (ProofLib.progKeep R_j) s1).mem =
            ProofLib.stripExecOutside (ProofLib.progKeep R_j) s1.mem := by cases s1; rfl
        rw [hpc_eq, hmem_eq] at hfe'
        unfold Program.fetchMem at hfe' ⊢
        rw [hext_R] at hfe'
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hfe'
        by_cases hal_pc : s1.pc.toNat % 4 = 0
        · simp only [hal_pc, ne_eq, not_true_eq_false, ↓reduceIte] at hfe'
          split at hfe'
          · contradiction
          · rename_i hce'
            simp only [Bool.not_eq_true', Bool.not_eq_false] at hce'
            have hkeep0 : ProofLib.progKeep R_j s1.pc = true := by
              have hce0 := hce'
              unfold Memory.canExec at hce0
              rw [Memory.allPerm_iff] at hce0
              have hx0 := hce0 0 (by omega)
              have hk := (ProofLib.strip_perm_x_imp hx0).2
              simpa using hk
            have hoff_lt : (s1.pc - R_j.base).toNat < R_j.code.length :=
              of_decide_eq_true hkeep0
            have hpc_off : R_j.base + BitVec.ofNat 64 (s1.pc - R_j.base).toNat = s1.pc := by
              simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
              bv_lin
            have hext_P_pc : P.externAt? s1.pc = none :=
              hpc_off ▸ hext_blk (s1.pc - R_j.base).toNat hoff_lt
            rw [hext_P_pc]
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hal_pc, ne_eq, not_true_eq_false]
            have hce : s1.mem.canExec s1.pc 4 = true := by
              unfold Memory.canExec at hce' ⊢
              rw [Memory.allPerm_iff] at hce' ⊢
              intro k hk
              have hxk := hce' k hk
              rwa [ProofLib.strip_perm_of_keep (ProofLib.strip_perm_x_imp hxk).2] at hxk
            have hr32 :
                (ProofLib.stripExecOutside (ProofLib.progKeep R_j) s1.mem).read32 s1.pc =
                  s1.mem.read32 s1.pc := by
              simp [Memory.read32, ProofLib.strip_read8]
            rw [hr32] at hfe'
            simp only [hce, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact hfe'
        · simp only [hal_pc, ne_eq, not_false_eq_true, ↓reduceIte] at hfe'
          contradiction
      have hev_R : R_j.evalInst inst (ProofLib.stripS (ProofLib.progKeep R_j) s1) =
          ProofLib.stripS (ProofLib.progKeep R_j) (execInst inst s1) := by
        rw [Arm64.evalInst_eq_execInst_of_not_isSvc0 hnsvc0, ProofLib.execInst_stripS hnsvc0]
      have hstep_P : Step P s1 (execInst inst s1) := by
        have := Step.exec (prog := P) hr1 hfe_P
        rwa [Arm64.evalInst_eq_execInst_of_not_isSvc0 hnsvc0] at this
      obtain ⟨sf, hsf_eq, hsteps_P, hnsp_rest, horacle, hsym⟩ :=
        ih hrun_f (execInst inst s1) hev_R (hstep_P.codeLoaded hL1)
      exact ⟨sf, hsf_eq, .step hstep_P hsteps_P,
        ProofLib.NonSyscallPreserved.trans
          (ProofLib.execInst_nonSyscallPreserved_of_not_isSvc0 hnsvc0 s1) hnsp_rest,
        horacle.trans (by
          have ht := Arm64.evalInst_oracle_of_standard (prog := ({} : Program)) rfl inst s1
          simpa only [Arm64.evalInst_eq_execInst_of_not_isSvc0 hnsvc0] using ht),
        hsym.trans hstep_P.symtab_eq⟩

set_option maxRecDepth 200000 in
/-- Lift a pure `SepWP` execution on `fuPC1.rebase fuPl1.base (fun _ => none)` to any `P : Program`
    with no hooks inside the 624-byte body of `alloyRlpHeapMultiLib.blocks[64]`. -/
theorem sepWP_seg_block1_pure [RlpHeapPlaced] {P : Program}
    (hext_blk : ∀ off : Nat, off < 624 →
      P.externAt? (fuMpl.base 64 + BitVec.ofNat 64 off) = none)
    {mid target_pc : BitVec 64} {s : State} {Pre : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hcl : alloyRlpHeapMultiLib.CodeLoaded fuMpl s.mem)
    (hseg : ∀ s' : State, VerifiedLibraries.RustStd.SameCpuState s' s →
      SepWP (fuPC1.rebase fuPl1.base (fun _ => none)) mid s' Pre (fun sm' Pm =>
        ∀ sm : State, VerifiedLibraries.RustStd.SameCpuState sm sm' → alloyRlpHeapMultiLib.CodeLoaded fuMpl sm.mem →
          ProofLib.NonSyscallPreserved s sm → sm.oracle = s.oracle → sm.symtab = s.symtab →
          SepWP P target_pc sm Pm post oom)) :
    SepWP P target_pc s Pre post oom := by
  let R_1 : Program := fuPC1.rebase fuPl1.base (fun _ => none)
  let keep := ProofLib.progKeep R_1
  have hR_eq : R_1 = (alloyRlpHeapMultiLib.blockProgram fuMpl 64).rebase (fuMpl.base 64) (fun _ => none) := rfl
  have hL_R : R_1.CodeLoaded s.mem := (hcl 64 (by decide)).of_base_code rfl rfl
  have hext_R : ∀ pc, R_1.externAt? pc = none := by
    intro pc; rw [hR_eq]; exact MultiPlacedLib.externAt?_blockProgram_rebase_none _ _ _ _ _
  have hall : R_1.allInstrs (fun i => !i.isSvc0) = true := by
    rw [hR_eq]
    exact VerifiedLibraries.RustStd.blockProgram_rebase_allInstrs_not_isSvc0 alloyRlpHeapMultiLib fuMpl 64 fuBlockNoSvc0_1
  have hlen_R : R_1.code.length = 624 := by
    have hc : R_1.code = fuLib1.text.patched fuPl1 := rfl
    rw [hc, Obj.CodeBlock.length_patched, length_text_of_tree fu1_code_eq fu1_tree_size]
  have hext_R_blk : ∀ off : Nat, off < R_1.code.length →
      P.externAt? (R_1.base + BitVec.ofNat 64 off) = none := by
    rw [hlen_R]; exact hext_blk
  refine SepWP.of_reaches_pc fun R hm => ?_
  obtain ⟨R_view, hm_strip, hunstrip⟩ := ProofLib.strip_frame keep hm
  have hcpu_in : VerifiedLibraries.RustStd.SameCpuState (ProofLib.stripS keep s) s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨sm', hsteps', hout'⟩ :=
    SepWP.to_reaches_pc (hseg (ProofLib.stripS keep s) hcpu_in) hm_strip
      (fu_strip_codeLoaded hL_R)
  rcases hout' with ⟨_, hrun_m', Pm, hmm', hcont⟩ | ⟨_, hoom⟩
  · obtain ⟨sm, hsm_eq, hsteps_P, hnsp, horacle, hsym⟩ :=
      fu_steps_rebase_lift_block hext_R_blk hext_R hall hsteps' hrun_m' s rfl hL_R
    have hcl_m : alloyRlpHeapMultiLib.CodeLoaded fuMpl sm.mem :=
      fun k hk => hsteps_P.codeLoaded (hcl k hk)
    have hperm_eq : ∀ a, sm.mem.perm a = s.mem.perm a := fun a => congrFun hnsp.2.1 a
    have hmm'_mem : ProofLib.stripExecOutside keep sm.mem ⊨ Pm ∗ R_view := by
      have hm_eq : sm'.mem = ProofLib.stripExecOutside keep sm.mem := by rw [hsm_eq]; rfl
      rwa [← hm_eq]
    have hmm : sm.mem ⊨ Pm ∗ R := hunstrip hperm_eq hmm'_mem
    have hwp_cont := hcont sm (VerifiedLibraries.RustStd.SameCpuState.of_stripS_left hsm_eq) hcl_m hnsp horacle hsym
    exact fun hL_P => by
      obtain ⟨sf, hsteps2, hout2⟩ := SepWP.to_reaches_pc hwp_cont hmm (hsteps_P.codeLoaded hL_P)
      exact ⟨sf, hsteps_P.trans hsteps2, hout2⟩
  · rcases (satisfies_pure_sepConj _ _ _).mp hoom with ⟨hf, _⟩
    exact False.elim hf

end CaseStudies.AlloyRlp.Proofs.HeapUtf8
