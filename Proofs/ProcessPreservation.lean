module

public import CaseStudies.AlloyRlp.Spec.ProcessState
public import ProofLib.SepLogic.WP.StepsProcess
public import ProofLib.Process.PureMem
public import ProofLib.SepLogic.WPFrozen
public import ProofLib.Process.OracleEq
public import ProofLib.MallocngBridge

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.Process ProofLib
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The ordinary integer, branch and memory instructions used by the pure
exports. In particular, no system-register writes, floating-point arithmetic,
syscalls or store-exclusive oracle consumption are admitted. -/
def processNeutral : Instr → Bool
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield ..
  | .extr .. | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br ..
  | .blr .. | .ret .. | .nop | .hint .. | .barrier ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect ..
  | .dataProc1 .. | .dataProc2 .. | .dataProc3 .. | .crc32 ..
  | .ldr .. | .ldrLit .. | .str .. | .ldp .. | .stp .. | .ldnp .. | .stnp ..
  | .ldrSimd .. | .strSimd .. | .ldpSimd .. | .stpSimd .. => true
  | _ => false

theorem processNeutral_noSvc {inst : Instr} (h : processNeutral inst = true) :
    inst.isSvc0 = false := by
  cases inst <;> first | rfl | cases h


private def procAux (s : State) := (s.fpsr, s.exclFails)
private theorem aux_adv (s : State) : procAux s.advancePC = procAux s := by cases s; rfl
private theorem aux_pc (s : State) (p : BitVec 64) : procAux (s.setPC p) = procAux s := by cases s; rfl
private theorem aux_w64 (s : State) (r : Reg) (v : BitVec 64) : procAux (s.writeReg64 r v) = procAux s := by
  cases s; cases r <;> rfl
private theorem aux_w32 (s : State) (r : Reg) (v : BitVec 32) : procAux (s.writeReg32 r v) = procAux s := aux_w64 s r _
private theorem aux_w (s : State) (w : Width) (r : Reg) (v : BitVec 64) : procAux (s.writeReg w r v) = procAux s := aux_w64 s r _
private theorem aux_v128 (s : State) (r : BitVec 5) (v : BitVec 128) : procAux (s.writeVReg128 r v) = procAux s := by cases s; rfl
private theorem aux_ps (s : State) (p : PState) : procAux (s.setPState p) = procAux s := by cases s; rfl
private theorem aux_st (s : State) (st : ExecStatus) : procAux (s.setStatus st) = procAux s := by cases s; rfl
private theorem aux_mem (s : State) (m : Memory) : procAux (s.setMem m) = procAux s := by cases s; rfl

private theorem processNeutral_aux {inst : Instr} (h : processNeutral inst = true) (s : State) :
    procAux (execInst inst s) = procAux s := by
  cases inst <;> try (cases h)
  all_goals
    dsimp only [execInst, execInstWithSvc, execLdr, execLdrLit, execStr, execLdp, execStp,
      execAddSubImm, execLogicalImm, execMoveWide, execBitfield, execLogicalShift, execAddSubShift,
      execAddSubExt, execAddSubCarry, execCondCompare, execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    repeat' first
      | (simp only [aux_adv, aux_pc, aux_w64, aux_w32, aux_w, aux_v128, aux_ps, aux_st, aux_mem,
          apply_ite procAux, ite_self]; done)
      | split
    all_goals rfl

theorem processNeutral_preserves {inst : Instr} (h : processNeutral inst = true) (s : State) :
    NonHeapProcPreserved s (execInst inst s) := by
  have hn := processNeutral_noSvc h
  have hm : inst.isMsrTpidrEl0 = false := by
    cases inst <;> first | rfl | cases h
  have hv : inst.isSvc = false := by cases inst <;> first | rfl | cases h
  obtain ⟨hfs, ht, htp, hsig, hb, hbs, hphys, _⟩ := execInst_preserves_processFields hv hm s
  have ha := processNeutral_aux h s
  exact ⟨hfs, ht, htp, hbs,
    by simpa only [evalInst_pureMem] using (evalInst_oracle_of_standard (prog := Program.pureMem) rfl inst s),
    by simpa only [evalInst_pureMem] using (evalInst_symtab Program.pureMem inst s), hsig, congrArg Prod.fst ha, hb,
    (execInst_brk_oracle_of_not_isSvc0 hn s).2.2.2.2.1,
    congrArg Prod.snd ha, execInst_sigAltStack_of_not_isSvc0 hn s, hphys⟩

theorem nonHeapProc_refl (s : State) : NonHeapProcPreserved s s := by
  simp [NonHeapProcPreserved]

theorem nonHeapProc_trans {s0 sm sf : State}
    (hm : NonHeapProcPreserved s0 sm) (hf : NonHeapProcPreserved sm sf) :
    NonHeapProcPreserved s0 sf := by
  rcases hm with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  rcases hf with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13⟩

/-- A trace confined to checked code preserves all non-heap process fields. -/
theorem neutral_steps {P : Program} (hall : P.allInstrs processNeutral = true)
    (hext : ∀ pc, P.externAt? pc = none) {s sf : State}
    (hs : Steps P s sf) (hcode : P.CodeLoaded s.mem) (hin : P.ExecOnlyIn s.mem) :
    NonHeapProcPreserved s sf := by
  induction hs with
  | refl => exact nonHeapProc_refl _
  | @step s1 s2 s3 hstep hrest ih =>
    cases hstep with
    | exec hr hf =>
      have hn := Program.fetchMem_of_allInstrs hall hcode hin _ _ hf
      have he := evalInst_eq_execInst_of_not_isSvc0 (processNeutral_noSvc hn) s1 (prog := P)
      have hp := execInst_perm_of_not_isSvc0 (processNeutral_noSvc hn) s1
      apply nonHeapProc_trans (he ▸ processNeutral_preserves hn s1)
      apply ih (Step.exec hr hf |>.codeLoaded hcode)
      exact hin.of_perm_eq (he ▸ hp)
    | halt_unmapped hr hf he =>
      apply nonHeapProc_trans (show NonHeapProcPreserved s1 {s1 with status := .Halted} from nonHeapProc_refl s1)
      exact ih ((Step.halt_unmapped hr hf he).codeLoaded hcode) hin
    | extern hr he hk hsym => rw [hext] at he; contradiction
    | extern_fault hr he hk => rw [hext] at he; contradiction

/-- Preserve the code image when execute permission outside it is stripped. -/
theorem neutral_strip_code {P : Program} {m : Memory} (hc : P.CodeLoaded m) :
    P.CodeLoaded (stripExecOutside (progKeep P) m) := by
  refine Program.CodeLoaded.intro hc.aligned hc.no_wrap fun i hi => ?_
  have hk : progKeep P (P.base + BitVec.ofNat 64 i) = true := by
    simp only [progKeep, decide_eq_true_eq]
    have hn := hc.no_wrap
    have he : P.base + BitVec.ofNat 64 i - P.base = BitVec.ofNat 64 i := by bv_omega
    rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  rw [strip_read8, strip_perm_of_keep hk, strip_isLazyFree]
  exact ⟨hc.byte_eq i hi, hc.perm_eq i hi, hc.isLazyFree_eq i hi⟩


theorem neutral_execOnlyIn (P : Program) (m : Memory) :
    P.ExecOnlyIn (stripExecOutside (progKeep P) m) := by
  intro a ha
  exact of_decide_eq_true (strip_perm_x_imp ha).2

/-- Add process preservation to a total contract for checked, hook-free code.
Execution outside the code image is disabled in a temporary permission view;
total correctness supplies a returning run in that view, which is lifted back
with its arbitrary caller frame. Thus no restriction on the caller's executable
memory or return address is added. -/
theorem subroutine_ok_add_process {α : Type} {P : Program} {entry : BitVec 64} {spec : Spec α}
    (hsub : subroutine_ok P entry spec)
    (hall : P.allInstrs processNeutral = true)
    (hext : ∀ pc, P.externAt? pc = none)
    (hsvc : P.svc = Syscall.standard := by rfl)
    (hpanic : spec.onPanic = fun _ _ _ => ⌜False⌝ := by rfl)
    (hexit : spec.onExit = fun _ _ _ _ => ⌜False⌝ := by rfl)
    (hoom : spec.onOom = fun _ _ _ => ⌜False⌝ := by rfl)
    (hpre : ∀ x s m, spec.pre x (s.setMem m) = spec.pre x s := by intros; rfl)
    (hpost : ∀ x s0 sf m0 mf, spec.post x (s0.setMem m0) (sf.setMem mf) = spec.post x s0 sf := by intros; rfl) :
    subroutine_ok P entry {spec with post := fun x s0 sf =>
      (SepProp.pure (NonHeapProcPreserved s0 sf)) ∗ spec.post x s0 sf} := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hm hsp hcode
  let keep := progKeep P
  obtain ⟨Rv, hmv, hrestore⟩ := strip_frame keep hm
  let sv := stripS keep s0
  have hcv : P.CodeLoaded sv.mem := neutral_strip_code hcode
  have hmv' : sv.mem ⊨ spec.pre x sv ∗ Rv := by
    change stripExecOutside keep s0.mem ⊨ spec.pre x (s0.setMem _) ∗ Rv
    rw [hpre]; exact hmv
  obtain ⟨fv, hvsteps, hvout⟩ := subroutine_ok_elim_steps_outcome hsub x Rv sv hpc hrun hmv' hsp hcv
  rcases hvout with ⟨hret, hcc, hq⟩ | ⟨_, hp⟩ | ⟨_, _, he⟩ | ⟨_, ho⟩
  · have hn := neutral_steps hall hext hvsteps hcv (neutral_execOnlyIn P s0.mem)
    have hns : ∀ (m : Memory) (pc : BitVec 64) (inst : Instr),
        s0.mem.KeepsFrozen m → keep pc = true → keep (pc + 1#64) = true →
        keep (pc + 2#64) = true → keep (pc + 3#64) = true →
        Program.pureMem.fetchMem m pc = some inst → inst.isSvc0 = false := by
      intro m pc inst hk h0 h1 h2 h3 hf
      have hc : P.CodeLoaded m := hcode.of_keepsFrozen hk
      have hp : P.fetchMem m pc = some inst := by
        have hh : Program.pureMem.externAt? pc = none := rfl
        simpa only [Program.fetchMem, hext, hh, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte] using hf
      have hal : pc.toNat % 4 = 0 := by
        unfold Program.fetchMem at hp
        split at hp
        · contradiction
        split at hp
        · contradiction
        · rename_i h; omega
      have hb := hc.no_wrap
      have hn0 : (pc - P.base).toNat < P.code.length := by simpa only [keep, progKeep, decide_eq_true_eq] using h0
      have hn3 : (pc + 3#64 - P.base).toNat < P.code.length := by simpa only [keep, progKeep, decide_eq_true_eq] using h3
      have hin : (pc - P.base).toNat + 4 ≤ P.code.length := by bv_omega
      exact processNeutral_noSvc (Program.fetchMem_of_allInstrs_holdsBytes_in_code hall
        hc.aligned hc.no_wrap (fun i hi => ⟨hc.byte_eq i hi, hc.perm_eq i hi, hc.isLazyFree_eq i hi⟩) hin hp)
    have hvpure := Arm64.Process.Steps.toPureMem_of_no_extern hext hvsteps hret.2.2 hsvc
    obtain ⟨sf, hfv, hs, hproc⟩ := steps_pureMem_lift_stripS keep hns rfl
      (Memory.KeepsFrozen.refl _) hvpure hret.2.2
    have hfields : NonHeapProcPreserved s0 sf := by
      rw [hfv] at hn
      exact hn
    have hperm := hproc.2.1
    have hmem : sf.mem ⊨ spec.post x s0 sf ∗ R := by
      apply hrestore (fun a => congrFun hperm a)
      rw [hfv] at hq
      change stripExecOutside keep sf.mem ⊨ spec.post x (s0.setMem _) (sf.setMem _) ∗ Rv at hq
      rwa [hpost] at hq
    refine ⟨sf, Steps.of_sameHooks (P := P) (Q := Program.pureMem)
      (by intro pc; rw [hext]; rfl) hsvc.symm hs, Or.inl ⟨?_, ?_, ?_⟩⟩
    · rw [hfv] at hret; exact hret
    · rw [hfv] at hcc; exact hcc
    · exact Satisfies.mono (sepConj_mono_left (Entails.pure_right hfields (Entails.refl _))) hmem
  · rw [hpanic] at hp; exact False.elim (not_satisfies_false_sepConj hp)
  · rw [hexit] at he; exact False.elim (not_satisfies_false_sepConj he)
  · rw [hoom] at ho; exact False.elim (not_satisfies_false_sepConj ho)

end CaseStudies.AlloyRlp.Proofs
