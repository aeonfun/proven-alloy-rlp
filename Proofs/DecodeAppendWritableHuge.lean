module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableWrappers
public import VerifiedLibraries.Mallocng.Proofs.MallocLargeProof
public import VerifiedLibraries.Mallocng.Proofs.PlacedMallocLargeHelpers

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.AppendWritableWrappers
open Arm64 Arm64.Obj ProofLib ProofLib.SepLogic VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

theorem SepWP.step_svc_oom_huge_mmap {prog : Program} {target_pc : BitVec 64}
    {s s0 : State} {P : SepProp} {post : State → SepProp → Prop}
    {svc : State → State} {pc : BitVec 64} {rawLen : Nat}
    (hProgSvc : prog.svc = svc)
    (hpc : s.pc = pc)
    (hSvc : AppendWritableSvcValid svc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.system false 0#16))
    (hx8 : s.readReg64 .x8 = 222#64)
    (hprot : s.readReg64 .x2 = 3#64)
    (hflags : s.readReg64 .x3 = 0x22#64)
    (hoff : s.readReg64 .x5 = 0#64)
    (hlen_eq : (s.readReg64 .x1).toNat = rawLen)
    (hGt62 : 2 ^ 62 < rawLen)
    (hfs : s.fs = s0.fs)
    (htrace : s.trace = s0.trace)
    (hperm : s.mem.perm = s0.mem.perm) :
    SepWP prog target_pc s P post
      (fun sf =>
        ⌜sf.fs = s0.fs ∧ sf.trace = s0.trace ∧
         MallocngMappedDelta 0 0 s0.mem sf.mem ∧
         (MallocngSanitizedSvc svc → MallocngNoGapOrPhys sf (pageAlignUp rawLen))⌝) := by
  apply SepWP.of_reaches_pc
  intro R hm
  have hfetch' : prog.fetch s.pc = some (.system false 0#16) := hpc.symm ▸ hfetch
  apply reaches_pc_step hrun hfetch'
  have hx8' : s.readReg64 Reg.x8 = SYS_MMAP := hx8
  have hLenNe : s.readReg64 .x1 ≠ 0#64 := by
    intro hZ
    rw [hZ] at hlen_eq
    simp at hlen_eq
    omega
  have hSanNone : sanitizeMmapAddr s.mem (s.oracle.mmap s.oracleIdx)
      (pageAlignUp (s.readReg64 .x1).toNat) = none := by
    rw [hlen_eq]
    exact huge_rawLen_sanitize_none s.mem _ hGt62
  have hEval : prog.evalInst (.system false 0#16) s = s.setStatus .OutOfMemory := by
    rw [Program.evalInst_svc0, hProgSvc]
    unfold evalSvc
    dsimp only
    rw [(hSvc s).2.2.1 hx8' (by intro hf; rw [hflags] at hf; cases hf), execMmap_oom s hprot hflags hoff hLenNe hSanNone]
    cases s
    simp [State.setStatus]
  rw [hEval]
  refine reaches_pc_oom rfl ?_
  rw [satisfies_pure_sepConj]
  refine ⟨⟨by simp [State.setStatus, hfs], by simp [State.setStatus, htrace],
    ⟨[], Nat.zero_le 0, Nat.zero_le 0, fun a ha => Or.inl ?_⟩,
    fun _ => Or.inl (huge_rawLen_no_gap _ hGt62)⟩, ?_⟩
  · simpa [State.setStatus, hperm] using ha
  · simpa [State.setStatus] using Satisfies.drop_left hm


theorem SepWP.step_svc_oom_huge_mmap_placed {prog : Program} {target_pc : BitVec 64}
    {s s0 : State} {P : SepProp} {post : State → SepProp → Prop}
    {svc : State → State} {pc : BitVec 64} {rawLen : Nat}
    (hProgSvc : prog.svc = svc) (hpc : s.pc = pc)
    (hSvc : AppendWritableSvcValid svc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.system false 0#16))
    (hx8 : s.readReg64 .x8 = 222#64) (hprot : s.readReg64 .x2 = 3#64)
    (hflags : s.readReg64 .x3 = 0x22#64) (hoff : s.readReg64 .x5 = 0#64)
    (hlen_eq : (s.readReg64 .x1).toNat = rawLen) (hGt62 : 2 ^ 62 < rawLen)
    (hfs : s.fs = s0.fs) (htrace : s.trace = s0.trace)
    (hsig : s.sigActions = s0.sigActions) (hperm : s.mem.perm = s0.mem.perm) :
    SepWP prog target_pc s P post
      (fun sf =>
        ⌜sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
         sf.mem.perm = s0.mem.perm ∧ MallocngMappedDelta 0 0 s0.mem sf.mem ∧
         (MallocngSanitizedSvc svc → MallocngNoGapOrPhys sf (pageAlignUp rawLen))⌝) := by
  apply SepWP.of_reaches_pc
  intro R hm
  have hfetch' : prog.fetch s.pc = some (.system false 0#16) := hpc.symm ▸ hfetch
  apply reaches_pc_step hrun hfetch'
  have hx8' : s.readReg64 Reg.x8 = SYS_MMAP := hx8
  have hLenNe : s.readReg64 .x1 ≠ 0#64 := by
    intro hZ; rw [hZ] at hlen_eq; simp at hlen_eq; omega
  have hSanNone : sanitizeMmapAddr s.mem (s.oracle.mmap s.oracleIdx)
      (pageAlignUp (s.readReg64 .x1).toNat) = none := by
    rw [hlen_eq]; exact huge_rawLen_sanitize_none s.mem _ hGt62
  have hEval : prog.evalInst (.system false 0#16) s = s.setStatus .OutOfMemory := by
    rw [Program.evalInst_svc0, hProgSvc]
    unfold evalSvc; dsimp only
    rw [(hSvc s).2.2.1 hx8' (by intro hf; rw [hflags] at hf; cases hf), execMmap_oom s hprot hflags hoff hLenNe hSanNone]
    cases s; simp [State.setStatus]
  rw [hEval]
  refine reaches_pc_oom rfl ?_
  rw [satisfies_pure_sepConj]
  refine ⟨⟨by simp [State.setStatus, hfs], by simp [State.setStatus, htrace],
    by simp [State.setStatus, hsig], by simp [State.setStatus, hperm],
    ⟨[], Nat.zero_le 0, Nat.zero_le 0, fun a ha => Or.inl (by simpa [State.setStatus, hperm] using ha)⟩,
    fun _ => Or.inl (huge_rawLen_no_gap _ hGt62)⟩, ?_⟩
  simpa [State.setStatus] using Satisfies.drop_left hm


end CaseStudies.AlloyRlp.Proofs.AppendWritableWrappers
