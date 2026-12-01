/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkPhysical
public import VerifiedLibraries.Mallocng.Proofs.AllocMetaHelpers

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- The real brk growth rule, retaining the physical-sufficiency fact proved
by the actual SVC. This follows the upstream step_svc_brk_grow proof and
retains all its success, rejection, and terminal-OOM branches. -/
theorem raw_step_svc_brk_grow {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc newBrk : BitVec 64}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.system false 0#16))
    (hx0 : s.readReg64 .x0 = newBrk)
    (hne : newBrk ≠ 0#64)
    (hBrkMin : s.brkStart.toNat ≤ newBrk.toNat)
    (hLt : s.brk.toNat < newBrk.toNat)
    (hAlignOld : 4096 ∣ s.brk.toNat)
    (hAlignNew : 4096 ∣ newBrk.toNat)
    (hsvc : prog.evalInst (.system false 0#16) s = execBrk s)
    (hSuccess : ∀ m' : Memory,
      newBrk.toNat ≤ 2 ^ 48 →
      newBrk.toNat - s.brk.toNat ≤ s.physMemAvail →
      s.mem.canMap s.brk (newBrk.toNat - s.brk.toNat) = true →
      m' = s.mem.mapZero s.brk (newBrk.toNat - s.brk.toNat) →
      MallocngMappedDelta 1 (newBrk.toNat - s.brk.toNat) s.mem m' →
      SepWP prog target_pc
        (((((s.setBrk newBrk).setMem m').setPhysMemAvail
          (s.physMemAvail - (newBrk.toNat - s.brk.toNat))).writeReg64 .x0 newBrk).setPC (pc + 4#64))
        ((s.brk ↦ₛ List.replicate (newBrk.toNat - s.brk.toNat) 0#8) ∗
          memMapped s.brk (newBrk.toNat - s.brk.toNat) ∗ P) post oom)
    (hFail :
      SepWP prog target_pc
        ((s.writeReg64 .x0 s.brk).setPC (pc + 4#64)) P post oom)
    (hOom : s.physMemAvail < newBrk.toNat - s.brk.toNat →
      ∀ R, (s.mem ⊨ P ∗ R) → (s.mem ⊨ oom (s.setStatus .OutOfMemory) ∗ R)) :
    SepWP prog target_pc s P post oom := by
  apply SepWP.of_reaches_pc
  intro R hm
  have hfetch' : prog.fetch s.pc = some (.system false 0#16) := hpc.symm ▸ hfetch
  apply reaches_pc_step hrun hfetch'
  rw [hsvc]
  have hx0_ne : s.readReg64 .x0 ≠ 0#64 := hx0 ▸ hne
  have hAlignOldEq : pageAlignUp s.brk.toNat = s.brk.toNat := pageAlignUp_of_dvd hAlignOld
  have hAlignNewEq : pageAlignUp (s.readReg64 .x0).toNat = newBrk.toNat := by
    rw [hx0]; exact pageAlignUp_of_dvd hAlignNew
  have hBaseEq : BitVec.ofNat 64 (pageAlignUp s.brk.toNat) = s.brk := by
    rw [hAlignOldEq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hUle : s.brkStart.ule (s.readReg64 .x0) = true := by
    rw [hx0, BitVec.ule_iff_toNat_le]; exact hBrkMin
  have hLtPage : pageAlignUp s.brk.toNat < pageAlignUp (s.readReg64 .x0).toNat := by
    rw [hAlignOldEq, hAlignNewEq]; exact hLt
  have hstFail : (s.writeReg64 .x0 s.brk).advancePC =
      (s.writeReg64 .x0 s.brk).setPC (pc + 4#64) := by
    cases s
    simp [State.writeReg64, State.advancePC, State.setPC] at hpc ⊢
    exact hpc
  by_cases hFit : newBrk.toNat + BRK_GUARD_GAP ≤ USER_VA_LIMIT
  · cases hMap : s.mem.canMap (BitVec.ofNat 64 (pageAlignUp s.brk.toNat))
        (pageAlignUp (s.readReg64 .x0).toNat - pageAlignUp s.brk.toNat + BRK_GUARD_GAP) with
    | false =>
      rw [execBrk_fail s hx0_ne (Or.inr ⟨hLtPage, Or.inr hMap⟩), hstFail]
      exact SepWP.to_reaches_pc hFail hm
    | true =>
      by_cases hPhys : pageAlignUp (s.readReg64 .x0).toNat - pageAlignUp s.brk.toNat ≤ s.physMemAvail
      · rw [execBrk_grow_ok s hx0_ne hUle (fun _ => by rw [hAlignNewEq]; exact hFit)
          (Nat.le_of_lt hLtPage) (fun _ => hMap) hPhys]
        rw [hBaseEq, hAlignNewEq, hAlignOldEq, hx0]
        have hFit' : newBrk.toNat ≤ 2 ^ 48 := by
          unfold BRK_GUARD_GAP PAGE_SIZE USER_VA_LIMIT at hFit; omega
        have hMap' : s.mem.canMap s.brk (newBrk.toNat - s.brk.toNat) = true := by
          rw [hBaseEq, hAlignNewEq, hAlignOldEq] at hMap
          rw [Memory.canMap, Memory.allPerm_iff] at hMap ⊢
          intro i hi
          exact hMap i (by unfold BRK_GUARD_GAP PAGE_SIZE; omega)
        have hm' := Satisfies.mapZero_bytes_mapped hm hMap' (by omega)
        have hm'' :
            (s.mem.mapZero s.brk (newBrk.toNat - s.brk.toNat)) ⊨
              ((s.brk ↦ₛ List.replicate (newBrk.toNat - s.brk.toNat) 0#8) ∗
          memMapped s.brk (newBrk.toNat - s.brk.toNat) ∗ P) ∗ R := by
          simpa [sepConj_assoc] using hm'
        have hDelta : MallocngMappedDelta 1 (newBrk.toNat - s.brk.toNat) s.mem
            (s.mem.mapZero s.brk (newBrk.toNat - s.brk.toNat)) := by
          refine ⟨[(s.brk, newBrk.toNat - s.brk.toNat)], by simp, by simp, fun a ha => ?_⟩
          by_cases hIn : (a - s.brk).toNat < newBrk.toNat - s.brk.toNat
          · exact Or.inr ⟨(s.brk, newBrk.toNat - s.brk.toNat), List.Mem.head _, hIn⟩
          · left
            have hPerm := Memory.perm_mapZero s.mem s.brk (newBrk.toNat - s.brk.toNat) a
            rw [hPerm] at ha
            simp only [hIn, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ha
            exact ha
        have hst :
            ((((s.setBrk newBrk).setMem
              (s.mem.mapZero s.brk (newBrk.toNat - s.brk.toNat))).setPhysMemAvail
              (s.physMemAvail - (newBrk.toNat - s.brk.toNat))).writeReg64
              .x0 newBrk).advancePC =
            (((((s.setBrk newBrk).setMem
              (s.mem.mapZero s.brk (newBrk.toNat - s.brk.toNat))).setPhysMemAvail
              (s.physMemAvail - (newBrk.toNat - s.brk.toNat))).writeReg64
              .x0 newBrk).setPC (pc + 4#64)) := by
          cases s
          simp [State.setBrk, State.setMem, State.setPhysMemAvail, State.writeReg64,
            State.advancePC, State.setPC] at hpc ⊢
          exact hpc
        rw [hst]
        rw [hAlignNewEq, hAlignOldEq] at hPhys
        exact SepWP.to_reaches_pc (hSuccess _ hFit' hPhys hMap' rfl hDelta) hm''
      · rw [execBrk_oom s hx0_ne hUle hLtPage (by rw [hAlignNewEq]; exact hFit) hMap hPhys]
        rw [hAlignNewEq, hAlignOldEq] at hPhys
        exact reaches_pc_oom rfl (by simpa [State.setStatus] using hOom (by omega) R hm)
  · have hNotFit : ¬ (pageAlignUp (s.readReg64 .x0).toNat + BRK_GUARD_GAP ≤ USER_VA_LIMIT) := by
      rwa [hAlignNewEq]
    rw [execBrk_fail s hx0_ne (Or.inr ⟨hLtPage, Or.inl hNotFit⟩), hstFail]
    exact SepWP.to_reaches_pc hFail hm

end CaseStudies.AlloyRlp.Proofs.Raw
