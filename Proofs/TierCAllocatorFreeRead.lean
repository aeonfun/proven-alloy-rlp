/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocRead
public import VerifiedLibraries.Mallocng.Proofs.GetMetaHelpers
public import VerifiedLibraries.Mallocng.Proofs.PlacedLibcFreeHelpers

/-!
# Placed `__libc_free` Stage 1 (`+0x000` to `+0x200`)

Verifies `__libc_free` (`blk06`) on non-null `p` from entry through the 48-byte prologue spill and
read-only metadata, size-class, stride, and canary checks up to the in-band header clear at
`b + 0x200#64` (`libcFree_stage1_ok`).
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.AlloyRlp.Proofs.TierCFree

open Arm64 Arm64.Obj ProofLib ProofLib.SepLogic ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCFreeMpl [RlpTierCHeapPlaced] := nestedMpl
gen_block_fetches tierCFree 24 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 215 rebase rho sub [0 → 856]
gen_placed_odd_sites tierCFreePC24 tierCFreeLib24 tierCFreeTree24
  tierCFree24_code_eq tierCFree24_tree_size
  via_placement tierCFreePl24 tierCFreePlaceable24 [224 → 228]

@[simp, arm64_norm, wp_norm] theorem context_address [RlpTierCHeapPlaced] :
    tierCFreePl24.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := rfl

@[simp, arm64_norm, wp_norm] theorem sizeClasses_address [RlpTierCHeapPlaced] :
    tierCFreePl24.ρ "__malloc_size_classes" = tierCEnframeStoreAddrs.sizeClasses := rfl

private theorem pointsTo64_split_lo8 (a : BitVec 64) (w : BitVec 64) :
    (a ↦₆₄ w) = ((a ↦₈ w.extractLsb' 0 8) ∗ ((a + 1#64) ↦ₛ (unpack64 w).drop 1)) := by
  have h : unpack64 w = [w.extractLsb' 0 8] ++ (unpack64 w).drop 1 := by simp [unpack64]
  conv => lhs; rw [pointsTo64_eq_pointsToBytes, h]
  simp only [pointsToBytes_append, pointsToBytes_singleton, List.length_cons, List.length_nil, addr_norm]

private theorem pointsTo64_split_lo16 (a : BitVec 64) (w : BitVec 64) :
    (a ↦₆₄ w) = ((a ↦₁₆ w.extractLsb' 0 16) ∗ ((a + 2#64) ↦ₛ (unpack64 w).drop 2)) := by
  have h : unpack64 w = [w.extractLsb' 0 8, w.extractLsb' 8 8] ++ (unpack64 w).drop 2 := by simp [unpack64]
  conv => lhs; rw [pointsTo64_eq_pointsToBytes, h]
  rw [pointsToBytes_append, pointsToBytes2_eq_pointsTo16]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, addr_norm]
  rw [show (w.extractLsb' 8 8 ++ w.extractLsb' 0 8) = w.extractLsb' 0 16 by bv_bits]

private theorem hdrB_mask64 (b : BitVec 8) {idx : BitVec 32} (h : b.zeroExtend 32 &&& 0x1f#32 = idx) :
    b.zeroExtend 64 &&& 133143986207#64 = idx.zeroExtend 64 := by subst h; bv_robdd

@[simp, arm64_norm, wp_norm] private theorem trunc32_zx64_shl4 (x : BitVec 32) :
    (x.zeroExtend 64 <<< 4).truncate 32 = x <<< 4 := by bv_robdd

theorem split_sizeClass_roTablesAt (A : VerifiedLibraries.Mallocng.MallocngAddrs) {sc : Nat} (hsc : sc < 48) (R : SepProp) :
    ∃ Rest : SepProp, (MallocngRoTablesAt A ∗ R) =
      (((A.sizeClasses + BitVec.ofNat 64 (2 * sc)) ↦₁₆ᵣ BitVec.ofNat 16 (sizeClass sc)) ∗ Rest ∗ R) := by
  refine ⟨(A.sizeClasses ↦ᵣ sizeClassBytes.take (2 * sc)) ∗
    ((A.sizeClasses + BitVec.ofNat 64 (2 * sc + 2)) ↦ᵣ sizeClassBytes.drop (2 * sc + 2)) ∗
    (A.debruijnFree ↦ᵣ mallocngDebruijn32Table) ∗ (A.medCntTab ↦ᵣ mallocngMedCntTabBytes) ∗
    (A.smallCntTab ↦ᵣ mallocngSmallCntTabBytes) ∗ (A.debruijnAlloc ↦ᵣ mallocngDebruijn32Table), ?_⟩
  unfold MallocngRoTablesAt; change ((A.sizeClasses ↦ᵣ sizeClassBytes) ∗ _) ∗ R = _
  rw [pointsToBytesRO_split3 A.sizeClasses sizeClassBytes (2 * sc) 2 (by rw [sizeClassBytes_length]; omega),
    pointsToBytesRO_take2_eq_pointsTo16RO _ _ _ (by rw [sizeClassBytes_length]; omega),
    pack16_sizeClassBytes hsc]
  ac_rfl

private theorem ctx_toBytes_split_secret (ctx : BitVec 64) (c : CtxFields) :
    ∃ rest : List (BitVec 8), (ctx ↦ₛ c.toBytes) = ((ctx ↦₆₄ c.secret) ∗ ((ctx + 8#64) ↦ₛ rest)) := by
  refine ⟨unpack32 c.initDone ++ unpack32 c.mmapCounter ++ unpack64 c.freeMetaHead ++
    unpack64 c.availMeta ++ unpack64 c.availMetaCount ++ unpack64 c.availMetaAreaCount ++
    unpack64 c.metaAllocShift ++ unpack64 c.metaAreaHead ++ unpack64 c.metaAreaTail ++
    unpack64 c.availMetaAreas ++ c.active.flatMap unpack64 ++ c.usageByClass.flatMap unpack64 ++
    c.unmapSeq ++ c.bounces ++ [c.seq] ++ c.seqPad ++ unpack64 c.brk, ?_⟩
  simp only [CtxFields.toBytes, List.append_assoc, pointsToBytes_append, unpack64_length,
    ← pointsTo64_eq_pointsToBytes, addr_norm]

theorem bv32_toInt_of_lt31 {a : Nat} (ha : a < 2 ^ 31) : (BitVec.ofNat 32 a).toInt = (a : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega

theorem bv32_slt_iff_of_lt31 {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) = decide (a < b) := by
  rw [BitVec.slt, bv32_toInt_of_lt31 ha, bv32_toInt_of_lt31 hb]; by_cases h : a < b <;> simp [h] <;> omega

theorem bv32_sle_iff_of_lt31 {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 a).sle (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  rw [BitVec.sle, bv32_toInt_of_lt31 ha, bv32_toInt_of_lt31 hb]; by_cases h : a ≤ b <;> simp [h] <;> omega

theorem sxtw32_of_lt31 {n : Nat} (h : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
  have hLt : (BitVec.ofNat 32 n).ult (1#32 <<< 31) = true := by
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; change n % 4294967296 < 2147483648; omega
  rw [show BitVec.ofNat 64 n = (BitVec.ofNat 32 n).zeroExtend 64 by bv_omega]; revert hLt; bv_robdd

theorem sxtw_lsl1_sc {sc : Nat} (hsc : sc < 48) :
    (((BitVec.ofNat 64 sc).truncate 32).signExtend 64 <<< 1) = BitVec.ofNat 64 (2 * sc) := by
  rw [show (BitVec.ofNat 64 sc).truncate 32 = BitVec.ofNat 32 sc by bv_omega, sxtw32_of_lt31 (by omega)]; bv_omega

theorem sxtw_sbfm_sc {sc : Nat} (hsc : sc < 48) :
    ((BitVec.ofNat 64 sc >>> 0 &&& 4294967295#64 |||
      (if (BitVec.ofNat 64 sc).getLsbD 31 = true then BitVec.ofNat 64 (2 ^ 64 - 1) else 0#64) &&&
        BitVec.ofNat 64 ((2 ^ 32 - 1) <<< 32)) <<< 1) = BitVec.ofNat 64 (2 * sc) := by
  have h : (BitVec.ofNat 64 sc).ult 48#64 = true := by
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; change sc % (2 ^ 64) < 48; omega
  rw [show BitVec.ofNat 64 (2 * sc) = BitVec.ofNat 64 sc <<< 1 by bv_omega]; revert h; bv_robdd

private theorem madd32_idx_sc {idx scVal : Nat} (hsc : scVal < 65536) :
    0#32 + BitVec.ofNat 32 idx * (BitVec.ofNat 16 scVal).zeroExtend 32 = BitVec.ofNat 32 (idx * scVal) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hsc, Nat.mul_mod]

private theorem add32_sc_madd {idx scVal : Nat} (hsc : scVal < 65536) :
    (BitVec.ofNat 16 scVal).zeroExtend 32 + (0#32 + BitVec.ofNat 32 idx * (BitVec.ofNat 16 scVal).zeroExtend 32) =
      BitVec.ofNat 32 ((idx + 1) * scVal) := by
  rw [madd32_idx_sc hsc]; apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hsc, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sc16_ubfiz_shl4 {sc : Nat} (hsc : sc < 48) :
    ((BitVec.ofNat 16 (sizeClass sc)).zeroExtend 64 &&& 65535#64) <<< 4 = BitVec.ofNat 64 (16 * sizeClass sc) := by
  have ⟨_, hMax, _, _⟩ := sizeClass_bounds hsc
  rw [show ∀ x : BitVec 16, x.zeroExtend 64 &&& 65535#64 = x.zeroExtend 64 by intro x; bv_robdd]
  rw [show (BitVec.ofNat 16 (sizeClass sc)).zeroExtend 64 = BitVec.ofNat 64 (sizeClass sc) by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : sizeClass sc < 65536), Nat.mod_eq_of_lt (by omega : sizeClass sc < 2 ^ 64)]]
  bv_omega

private theorem maplen_shr4_sub1_ult_false {m tot : Nat} (hm0 : 0 < m) (hm48 : m * 4096 ≤ 2 ^ 48)
    (htot : tot < 2 ^ 27) (hoff : tot + 2 ≤ m * 256) :
    ((BitVec.ofNat 64 (m * 4096) >>> 4 - 1#64).ult ((BitVec.ofNat 32 tot).signExtend 64)) = false := by
  have hShr : BitVec.ofNat 64 (m * 4096) >>> 4 = BitVec.ofNat 64 (m * 256) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : m * 4096 < 2 ^ 64)]; omega
  rw [sxtw32_of_lt31 (by omega), hShr, show BitVec.ofNat 64 (m * 256) - 1#64 = BitVec.ofNat 64 (m * 256 - 1) by bv_omega,
    BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_ult_of_lt {n k : Nat} (hk : k < 2 ^ 64) (h : n < k) :
    (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 k) = true := by
  rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk]; exact h

theorem packedWord_sc63_mask (g : GroupDesc) (hLast : g.lastIdx ≤ 31)
    (hSc63 : g.sc = 63) (hMap : g.maplen < 2 ^ 52) :
    ((g.packedWord.extractLsb' 0 16).zeroExtend 32) &&& 0xfc0#32 = 0xfc0#32 := by
  have hL := bv64_ult_of_lt (by omega) (Nat.lt_succ_of_le hLast)
  have hM := bv64_ult_of_lt (k := 2 ^ 52) (by omega) hMap
  dsimp only [GroupDesc.packedWord]; rw [hSc63]; revert hL hM; bv_robdd

theorem packedWord_maplen_mask (g : GroupDesc) (hLast : g.lastIdx ≤ 31)
    (hSc : g.sc < 64) (hMap48 : g.maplen * 4096 ≤ 2 ^ 48) :
    g.packedWord &&& -4096#64 = BitVec.ofNat 64 (g.maplen * 4096) := by
  have hL := bv64_ult_of_lt (by omega) (Nat.lt_succ_of_le hLast)
  have hS := bv64_ult_of_lt (by omega) hSc
  have hM := bv64_ult_of_lt (k := 2 ^ 52) (by omega) (by omega : g.maplen < 2 ^ 52)
  rw [← show (BitVec.ofNat 64 g.maplen <<< 12) = BitVec.ofNat 64 (g.maplen * 4096) by bv_omega]
  dsimp only [GroupDesc.packedWord]; revert hL hS hM; bv_robdd

theorem packedWord_byte0_and31 (g : GroupDesc) (hLast : g.lastIdx ≤ 31) :
    ((g.packedWord.extractLsb' 0 8).zeroExtend 32) &&& 0x1f#32 = BitVec.ofNat 32 g.lastIdx ∧
    (((g.packedWord.extractLsb' 0 8).zeroExtend 64)) &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx := by
  have hL := bv64_ult_of_lt (by omega) (Nat.lt_succ_of_le hLast)
  refine ⟨?_, by dsimp only [GroupDesc.packedWord]; revert hL; bv_robdd⟩
  rw [show BitVec.ofNat 32 g.lastIdx = (BitVec.ofNat 64 g.lastIdx).truncate 32 by bv_omega]
  dsimp only [GroupDesc.packedWord]; revert hL; bv_robdd

private theorem hdr8_ule_0x9f (b : BitVec 8) :
    (b.zeroExtend 64).ule 0x9f#64 = (b.zeroExtend 32).ule 0x9f#32 ∧
    ((b.zeroExtend 64).truncate 32).ule 0x9f#32 = (b.zeroExtend 32).ule 0x9f#32 ∧
    (((b.zeroExtend 64).truncate 32).zeroExtend 64).ule 0x9f#64 = (b.zeroExtend 32).ule 0x9f#32 ∧
    (b >>> 5).zeroExtend 64 = ((b.zeroExtend 32) >>> 5).zeroExtend 64 :=
  ⟨by bv_robdd, by bv_robdd, by bv_robdd, by bv_robdd⟩

/-! ## Stack frame layout and shared epilogue -/

/-! ## Frame Preservation and Stack-Spill Bundles -/

def CalleeSaved22_28 (s0 s : State) : Prop :=
  s.readReg64 (.gpr 22#5) = s0.readReg64 (.gpr 22#5) ∧
  s.readReg64 (.gpr 23#5) = s0.readReg64 (.gpr 23#5) ∧
  s.readReg64 (.gpr 24#5) = s0.readReg64 (.gpr 24#5) ∧
  s.readReg64 (.gpr 25#5) = s0.readReg64 (.gpr 25#5) ∧
  s.readReg64 (.gpr 26#5) = s0.readReg64 (.gpr 26#5) ∧
  s.readReg64 (.gpr 27#5) = s0.readReg64 (.gpr 27#5) ∧
  s.readReg64 (.gpr 28#5) = s0.readReg64 (.gpr 28#5) ∧
  calleeSavedVRegs s = calleeSavedVRegs s0

theorem calleeSaved22_28_refl (s : State) : CalleeSaved22_28 s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem calleeSaved22_28_trans {s0 s1 s2 : State}
    (h01 : CalleeSaved22_28 s0 s1) (h12 : CalleeSaved22_28 s1 s2) :
    CalleeSaved22_28 s0 s2 :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, h12.2.2.1.trans h01.2.2.1,
   h12.2.2.2.1.trans h01.2.2.2.1, h12.2.2.2.2.1.trans h01.2.2.2.2.1,
   h12.2.2.2.2.2.1.trans h01.2.2.2.2.2.1, h12.2.2.2.2.2.2.1.trans h01.2.2.2.2.2.2.1,
   h12.2.2.2.2.2.2.2.trans h01.2.2.2.2.2.2.2⟩

theorem procPreserved_trans' {s0 s1 s2 : State}
    (h01 : MallocngProcPreserved s0 s1) (h12 : MallocngProcPreserved s1 s2) :
    MallocngProcPreserved s0 s2 :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, h12.2.2.1.trans h01.2.2.1,
   h12.2.2.2.1.trans h01.2.2.2.1, h12.2.2.2.2.1.trans h01.2.2.2.2.1,
   h12.2.2.2.2.2.1.trans h01.2.2.2.2.2.1, h12.2.2.2.2.2.2.trans h01.2.2.2.2.2.2⟩

/-- Pure state preservation across read-only basic blocks (`+0x028` to `+0x200`) of `__libc_free`. -/
def LibcFreeReadPres (s0 s : State) : Prop :=
  s.physMemAvail = s0.physMemAvail ∧ s.mem = s0.mem ∧ s.brk = s0.brk ∧ MallocngProcPreserved s0 s ∧
  s.sp = s0.sp ∧ s.spAligned = s0.spAligned ∧ CalleeSaved22_28 s0 s

theorem libcFreeReadPres_trans {s0 s1 s2 : State}
    (h01 : LibcFreeReadPres s0 s1) (h12 : LibcFreeReadPres s1 s2) :
    LibcFreeReadPres s0 s2 :=
by
  rcases h01 with ⟨hphys1, hm1, hb1, hp1, hsp1, hal1, hcs1⟩
  rcases h12 with ⟨hphys2, hm2, hb2, hp2, hsp2, hal2, hcs2⟩
  exact ⟨hphys2.trans hphys1, hm2.trans hm1, hb2.trans hb1,
    procPreserved_trans' hp1 hp2, hsp2.trans hsp1, hal2.trans hal1,
    calleeSaved22_28_trans hcs1 hcs2⟩

/-- Saved 48-byte prologue spill slots (`x29, x30, x19, x20, x21` and unused slot `w5`). -/
def LibcFreeSpillSlots (sp0 : BitVec 64) (s0 : State) (w5 : BitVec 64) : SepProp :=
  ((sp0 - 48#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
  ((sp0 - 40#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
  ((sp0 - 32#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
  ((sp0 - 24#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
  ((sp0 - 16#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
  ((sp0 - 8#64) ↦₆₄ w5)

/-- Spatial precondition used during read-only stages (`+0x028` to `+0x200`). -/
def libcFreeReadPre (A : VerifiedLibraries.Mallocng.MallocngAddrs) (st : MallocngSt) (Rest : SepProp) : SepProp :=
  MallocngRoTablesAt A ∗ (A.ctx ↦ₛ st.ctx.toBytes) ∗
  ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗ Rest

/-! ## Read-Only Basic-Block Stages -/

private theorem libcFree_hdr_ok [RlpTierCHeapPlaced] {b : BitVec 64} (hb : b = tierCFreePl24.base)
    {st : MallocngSt} {g : GroupDesc} {idx : Nat} {p : BitVec 64} {n effCost : Nat}
    (hF : LiveUserBlockFacts st g idx p n effCost) (Rest : SepProp)
    {s1 : State} (hpc : s1.pc = b + 0x28#64) (hrun : s1.status = .Running)
    (hx0 : s1.readReg64 .x0 = p) :
    let res := (g.slotEnd idx).toNat - (p.toNat + n)
    let r5 := min res 5
    let tot := (p.toNat - g.storage.toNat) / 16
    let hdrB : BitVec 8 := BitVec.ofNat 8 ((r5 <<< 5) ||| idx)
    let P := libcFreeReadPre tierCEnframeStoreAddrs st Rest
    SepWP (tierCFreePC24.rebase b (fun _ => none)) (b + 0x60#64) s1 P
      (sepPost (fun s2 => LibcFreeReadPres s1 s2 ∧ s2.readReg64 .x0 = p ∧
        s2.readReg64 .x2 = hdrB.zeroExtend 64 ∧
        s2.readReg64 .x4 = (BitVec.ofNat 32 tot).zeroExtend 64 ∧
        s2.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) P) (fun _ => ⌜False⌝) := by
  intro res r5 tot hdrB P
  subst b
  have hIdx31 : idx ≤ 31 := Nat.le_trans hF.idx_le_last hF.last_le_31
  have ⟨hHdrIdx, _, _, _⟩ := hdrByte_extract r5 idx (Nat.min_le_right _ _) hIdx31
  by_cases hShort : tot ≤ 0xffff
  · conv => arg 4; dsimp only [P, libcFreeReadPre]; rw [hF.focus_hdr_short hShort]
    wp_steps
    conv => arg 4; rw [← hF.focus_hdr_short hShort]
    refine SepWP.done rfl (by simp [hrun]) ⟨⟨?_, by simp [hx0], ?_, ?_, ?_⟩, Entails.refl _⟩
    · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [CalleeSaved22_28, calleeSavedVRegs]⟩
    · simp only [State.readReg64_setPC, State.readReg64_writeReg64, Reg.gpr.injEq, BitVec.reduceEq, reduceIte]; rfl
    · simp only [State.readReg64_setPC, State.readReg64_writeReg64, Reg.gpr.injEq, BitVec.reduceEq, reduceIte]
      change BitVec.zeroExtend 64 (BitVec.ofNat 16 tot) = (BitVec.ofNat 32 tot).zeroExtend 64; bv_omega
    · simp only [State.readReg64_setPC, State.readReg64_writeReg64, Reg.gpr.injEq, BitVec.reduceEq, reduceIte]
      exact hdrB_mask64 hdrB hHdrIdx
  · have hLong : 0xffff < tot := by omega
    have hTotLt27 := hF.totalOff_lt_27
    have hSleF : (BitVec.ofNat 32 tot).sle 0xffff#32 = false := by
      rw [show (0xffff#32 : BitVec 32) = BitVec.ofNat 32 0xffff from rfl, bv32_sle_iff_of_lt31 (by omega) (by omega)]
      simp [show ¬ (tot ≤ 0xffff) by omega]
    have hSltT : (0xffff#32).slt (BitVec.ofNat 32 tot) = true := by
      rw [show (0xffff#32 : BitVec 32) = BitVec.ofNat 32 0xffff from rfl, bv32_slt_iff_of_lt31 (by omega) (by omega)]
      simp [hLong]
    conv => arg 4; dsimp only [P, libcFreeReadPre]; rw [hF.focus_hdr_long hLong]
    wp_steps
    conv => arg 4; rw [← hF.focus_hdr_long hLong]
    refine SepWP.done rfl (by simp [hrun]) ⟨⟨?_, by simp [hx0], ?_, ?_, ?_⟩, Entails.refl _⟩
    · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [CalleeSaved22_28, calleeSavedVRegs]⟩
    · simp only [State.readReg64_setPC, State.readReg64_setPState, State.readReg64_writeReg64, Reg.gpr.injEq, BitVec.reduceEq, reduceIte]; rfl
    · simp only [State.readReg64_setPC, State.readReg64_setPState, State.readReg64_writeReg64, Reg.gpr.injEq, BitVec.reduceEq, reduceIte]; rfl
    · simp only [State.readReg64_setPC, State.readReg64_setPState, State.readReg64_writeReg64, Reg.gpr.injEq, BitVec.reduceEq, reduceIte]
      exact hdrB_mask64 hdrB hHdrIdx

private theorem libcFree_meta_ok [RlpTierCHeapPlaced] {b : BitVec 64} (hb : b = tierCFreePl24.base)
    {st : MallocngSt} {g : GroupDesc} {idx : Nat} {p : BitVec 64} {n effCost : Nat}
    {hdrB : BitVec 8} (hF : LiveUserBlockFacts st g idx p n effCost) (Rest : SepProp)
    {s2 : State} (hpc : s2.pc = b + 0x60#64) (hrun : s2.status = .Running)
    (hx0 : s2.readReg64 .x0 = p) (hx2 : s2.readReg64 .x2 = hdrB.zeroExtend 64)
    (hx4 : s2.readReg64 .x4 = (BitVec.ofNat 32 ((p.toNat - g.storage.toNat) / 16)).zeroExtend 64)
    (hx20 : s2.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) :
    let P := libcFreeReadPre tierCEnframeStoreAddrs st Rest
    SepWP (tierCFreePC24.rebase b (fun _ => none)) (b + 0x100#64) s2 P
      (sepPost (fun s3 => LibcFreeReadPres s2 s3 ∧ s3.readReg64 .x0 = p ∧
        s3.readReg64 .x2 = hdrB.zeroExtend 64 ∧
        s3.readReg64 .x4 = (BitVec.ofNat 32 ((p.toNat - g.storage.toNat) / 16)).zeroExtend 64 ∧
        s3.readReg64 .x5 = g.mem ∧
        s3.readReg64 .x7 = (g.packedWord.extractLsb' 0 8).zeroExtend 64 ∧
        s3.readReg64 .x9 = BitVec.ofNat 64 g.lastIdx ∧
        s3.readReg64 .x19 = g.metaPtr ∧
        s3.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) P) (fun _ => ⌜False⌝) := by
  intro P
  subst b
  have hIdx31 : idx ≤ 31 := Nat.le_trans hF.idx_le_last hF.last_le_31
  have hMemAddr : p + (-16#64 - ((BitVec.ofNat 32 ((p.toNat - g.storage.toNat) / 16) <<< 4).signExtend 64)) = g.mem :=
    group_mem_addr_of_totalOff hF.totalOff_lt_27
      (by have := hF.p_add_n_48; rw [← hF.p_eq_storage_off]; omega) hF.p_eq_storage_off
  have hMemAddrU : p + (0xfffffffffffffff0#64 - ((BitVec.ofNat 32 ((p.toNat - g.storage.toNat) / 16) <<< 4).signExtend 64)) = g.mem :=
    hMemAddr
  have ⟨hByte32, hByte64⟩ := packedWord_byte0_and31 g hF.last_le_31
  have hByteMask := hdrB_mask64 (g.packedWord.extractLsb' 0 8) hByte32
  have ⟨hAv1, hAv2⟩ := mask_ushiftRight_bit0_false g.availMask hIdx31 hF.avail_bit_false
  have ⟨hFr1, hFr2⟩ := mask_ushiftRight_bit0_false g.freedMask hIdx31 hF.freed_bit_false
  obtain ⟨ma, _, hMaBase, hFocusMa⟩ := hF.meta_page_base
  have hMaBase' : g.metaPtr &&& -4096#64 = ma.base := hMaBase
  obtain ⟨ctxRest, hCtxSplit⟩ := ctx_toBytes_split_secret tierCEnframeStoreAddrs.ctx st.ctx
  have hPageCtx := pageOf_add_lo12Of tierCEnframeStoreAddrs.ctx
  conv => arg 4; dsimp only [P, libcFreeReadPre]; rw [hF.focus_group_mem]
  wp_step; wp_step; wp_step; wp_step; wp_step
  conv => arg 4; rw [← hF.focus_group_mem, hF.focus_meta, pointsTo64_split_lo8 (g.metaPtr + 32#64) g.packedWord]
  wp_steps
  wp_if hle
  · wp_steps
    conv => arg 4; rw [← pointsTo64_split_lo8 (g.metaPtr + 32#64) g.packedWord, ← hF.focus_meta, hFocusMa, hCtxSplit]
    wp_steps
    conv => arg 4; rw [← hCtxSplit, ← hFocusMa]
    refine SepWP.done rfl (by simp [hrun])
      ⟨⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [CalleeSaved22_28, calleeSavedVRegs]⟩,
        by simp [hx0], by simp [hx2], by simp [hx4], by simp, by simp, ?_, by simp, by simp [hx20]⟩, Entails.refl _⟩
    simp only [State.readReg64_setPC, State.readReg64_setPState, State.readReg64_writeReg64, Reg.gpr.injEq, BitVec.reduceEq, reduceIte]
    exact hByte64
  · exfalso; have := hF.last_le_31; have := hF.idx_le_last
    rw [bv32_sle_iff_of_lt31 (by omega) (by omega), decide_eq_true_eq] at hle; omega

private theorem libcFree_sc_ok [RlpTierCHeapPlaced] {b : BitVec 64} (hb : b = tierCFreePl24.base)
    {st : MallocngSt} {g : GroupDesc} {idx : Nat} {p : BitVec 64} {n effCost : Nat}
    {hdrB : BitVec 8} (hF : LiveUserBlockFacts st g idx p n effCost) (Rest : SepProp)
    {s3 : State} (hpc : s3.pc = b + 0x100#64) (hrun : s3.status = .Running)
    (hx0 : s3.readReg64 .x0 = p) (hx2 : s3.readReg64 .x2 = hdrB.zeroExtend 64)
    (hx4 : s3.readReg64 .x4 = (BitVec.ofNat 32 ((p.toNat - g.storage.toNat) / 16)).zeroExtend 64)
    (hx5 : s3.readReg64 .x5 = g.mem)
    (hx7 : s3.readReg64 .x7 = (g.packedWord.extractLsb' 0 8).zeroExtend 64)
    (hx9 : s3.readReg64 .x9 = BitVec.ofNat 64 g.lastIdx)
    (hx19 : s3.readReg64 .x19 = g.metaPtr)
    (hx20 : s3.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) :
    let P := libcFreeReadPre tierCEnframeStoreAddrs st Rest
    SepWP (tierCFreePC24.rebase b (fun _ => none)) (b + 0x164#64) s3 P
      (sepPost (fun s4 => LibcFreeReadPres s3 s4 ∧ s4.readReg64 .x0 = p ∧
        s4.readReg64 .x2 = hdrB.zeroExtend 64 ∧
        s4.readReg64 .x4 = (BitVec.ofNat 32 ((p.toNat - g.storage.toNat) / 16)).zeroExtend 64 ∧
        s4.readReg64 .x5 = g.mem ∧
        s4.readReg64 .x7 = (g.packedWord.extractLsb' 0 8).zeroExtend 64 ∧
        s4.readReg64 .x8 = BitVec.ofNat 64 g.sc ∧
        s4.readReg64 .x9 = BitVec.ofNat 64 g.lastIdx ∧
        s4.readReg64 .x19 = g.metaPtr ∧
        s4.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) P) (fun _ => ⌜False⌝) := by
  intro P
  subst b
  have hSc64 : g.sc < 64 := by rcases hF.sc_cases with h | h <;> omega
  have hUbfxSc := packedWord_ubfx_sc g hF.last_le_31 hSc64 hF.maplen_lt_52
  conv => arg 4; dsimp only [P, libcFreeReadPre]; rw [hF.focus_meta, pointsTo64_split_lo16 (g.metaPtr + 32#64) g.packedWord]
  wp_step; wp_step; wp_step; wp_step
  conv => arg 4; rw [← pointsTo64_split_lo16 (g.metaPtr + 32#64) g.packedWord, ← hF.focus_meta]
  rcases hF.sc_cases with hsc48 | hsc63
  · wp_if hhi
    · exfalso
      rw [show (BitVec.ofNat 64 g.sc).truncate 32 = BitVec.ofNat 32 g.sc by bv_omega,
        BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hhi
      change 47 < g.sc % 4294967296 at hhi; omega
    · obtain ⟨roRest, hRoSplit⟩ := split_sizeClass_roTablesAt tierCEnframeStoreAddrs hsc48
        ((tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗ Rest)
      have hOffSc := sxtw_lsl1_sc hsc48
      have hSbfmSc := sxtw_sbfm_sc hsc48
      have ⟨_, huMax, _, _⟩ := sizeClass_bounds hsc48
      have ⟨hLow, hHigh⟩ := hF.sc_lt_48_off hsc48
      have hIdx31 : idx ≤ 31 := Nat.le_trans hF.idx_le_last hF.last_le_31
      have hMulB1 : idx * sizeClass g.sc ≤ 31 * 8191 := Nat.mul_le_mul hIdx31 huMax
      have hMulB2 : (idx + 1) * sizeClass g.sc ≤ 32 * 8191 := Nat.mul_le_mul (by omega) huMax
      have hTot27 := hF.totalOff_lt_27
      conv => arg 4; dsimp only [P, libcFreeReadPre]; rw [hRoSplit]
      wp_steps
      wp_if hge
      · wp_steps
        wp_if hlt
        · conv => arg 4; rw [← hRoSplit]
          refine SepWP.done rfl (by simp [hrun])
            ⟨⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [CalleeSaved22_28, calleeSavedVRegs]⟩,
              by simp [hx0], by simp [hx2], by simp [hx4], by simp [hx5], by simp [hx7],
              by simp, by simp [hx9], by simp [hx19], by simp [hx20]⟩, Entails.refl _⟩
        · exfalso
          rw [add32_sc_madd (by omega), bv32_slt_iff_of_lt31 (by omega) (by omega), decide_eq_true_eq] at hlt; omega
      · exfalso
        rw [madd32_idx_sc (by omega), bv32_sle_iff_of_lt31 (by omega) (by omega)] at hge
        simp [show idx * sizeClass g.sc ≤ (p.toNat - g.storage.toNat) / 16 by omega] at hge
  · wp_if hhi
    · have hSc63Mask := packedWord_sc63_mask g hF.last_le_31 hsc63 hF.maplen_lt_52
      wp_steps
      refine SepWP.done rfl (by simp [hrun])
        ⟨⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [CalleeSaved22_28, calleeSavedVRegs]⟩,
          by simp [hx0], by simp [hx2], by simp [hx4], by simp [hx5], by simp [hx7],
          by simp [hsc63], by simp [hx9], by simp [hx19], by simp [hx20]⟩, Entails.refl _⟩
    · exfalso
      rw [hsc63] at hhi; simp [BitVec.ult] at hhi

private theorem libcFree_stride_ok [RlpTierCHeapPlaced] {b : BitVec 64} (hb : b = tierCFreePl24.base)
    {st : MallocngSt} {g : GroupDesc} {idx : Nat} {p : BitVec 64} {n effCost : Nat}
    {hdrB : BitVec 8} (hF : LiveUserBlockFacts st g idx p n effCost) (Rest : SepProp)
    {s4 : State} (hpc : s4.pc = b + 0x164#64) (hrun : s4.status = .Running)
    (hx0 : s4.readReg64 .x0 = p) (hx2 : s4.readReg64 .x2 = hdrB.zeroExtend 64)
    (hx4 : s4.readReg64 .x4 = (BitVec.ofNat 32 ((p.toNat - g.storage.toNat) / 16)).zeroExtend 64)
    (hx5 : s4.readReg64 .x5 = g.mem)
    (hx7 : s4.readReg64 .x7 = (g.packedWord.extractLsb' 0 8).zeroExtend 64)
    (hx8 : s4.readReg64 .x8 = BitVec.ofNat 64 g.sc)
    (hx9 : s4.readReg64 .x9 = BitVec.ofNat 64 g.lastIdx)
    (hx19 : s4.readReg64 .x19 = g.metaPtr)
    (hx20 : s4.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) :
    let P := libcFreeReadPre tierCEnframeStoreAddrs st Rest
    SepWP (tierCFreePC24.rebase b (fun _ => none)) (b + 0x320#64) s4 P
      (sepPost (fun s5 => LibcFreeReadPres s4 s5 ∧ s5.readReg64 .x0 = p ∧
        s5.readReg64 .x2 = hdrB.zeroExtend 64 ∧
        s5.readReg64 .x3 = BitVec.ofNat 64 g.stride ∧
        s5.readReg64 .x5 = g.mem ∧
        s5.readReg64 .x9 = BitVec.ofNat 64 g.lastIdx ∧
        s5.readReg64 .x19 = g.metaPtr ∧
        s5.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) P) (fun _ => ⌜False⌝) := by
  intro P
  subst b
  have hSc64 : g.sc < 64 := by rcases hF.sc_cases with h | h <;> omega
  have hMapMask := packedWord_maplen_mask g hF.last_le_31 hSc64 hF.maplen_bytes_48
  have ⟨_, hByte64⟩ := packedWord_byte0_and31 g hF.last_le_31
  conv => arg 4; dsimp only [P, libcFreeReadPre]; rw [hF.focus_meta]
  wp_step; wp_step; wp_step
  conv => arg 4; rw [← hF.focus_meta]
  by_cases hMap0 : g.maplen = 0
  · have ⟨hsc48, _⟩ := hF.maplen_zero_sc hMap0
    have hStride : g.stride = 16 * sizeClass g.sc := by simp [GroupDesc.stride, slotStride, hMap0]
    have hOffSc := sxtw_lsl1_sc hsc48
    have hSbfmSc := sxtw_sbfm_sc hsc48
    have ⟨_, huMax, _, _⟩ := sizeClass_bounds hsc48
    obtain ⟨roRest, hRoSplit⟩ := split_sizeClass_roTablesAt tierCEnframeStoreAddrs hsc48
      ((tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗ Rest)
    wp_if heq
    · conv => arg 4; dsimp only [P, libcFreeReadPre]; rw [hRoSplit]
      wp_steps
      conv => arg 4; rw [← hRoSplit]
      refine SepWP.done rfl (by simp [hrun])
        ⟨⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [CalleeSaved22_28, calleeSavedVRegs]⟩,
          by simp [hx0], by simp [hx2], ?_, by simp [hx5], by simp [hx9], by simp [hx19], by simp [hx20]⟩, Entails.refl _⟩
      simp [hStride, sc16_ubfiz_shl4 hsc48]
    · exfalso; rw [hMap0] at heq; exact heq rfl
  · have hMapPos : 0 < g.maplen := Nat.pos_of_ne_zero hMap0
    have hMap48 := hF.maplen_bytes_48; have hTot27 := hF.totalOff_lt_27; have hMapOff := hF.maplen_pos_off hMapPos
    wp_if heq
    · exfalso
      have h0 : (BitVec.ofNat 64 (g.maplen * 4096)).toNat = 0 := by rw [heq]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0; omega
    · wp_steps
      wp_if hhs
      · wp_steps
        by_cases hLast0 : g.lastIdx = 0
        · have hStride : g.stride = g.maplen * 4096 - 16 := by simp [GroupDesc.stride, hLast0, hMapPos]
          wp_if hlastEq
          · refine SepWP.done rfl (by simp [hrun])
              ⟨⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [CalleeSaved22_28, calleeSavedVRegs]⟩,
                by simp [hx0], by simp [hx2], ?_, by simp [hx5], by simp [hx9], by simp [hx19], by simp [hx20]⟩, Entails.refl _⟩
            simp [hStride]; bv_omega
          · exfalso; rw [hLast0] at hlastEq; exact hlastEq rfl
        · have hsc48 : g.sc < 48 := by
            rcases hF.sc_cases with h | h; · exact h
            · exact absurd (hF.sc_63_props h).1 hLast0
          have hStride : g.stride = 16 * sizeClass g.sc := by simp [GroupDesc.stride, slotStride, hLast0]
          have hOffSc := sxtw_lsl1_sc hsc48
          have hSbfmSc := sxtw_sbfm_sc hsc48
          have ⟨_, huMax, _, _⟩ := sizeClass_bounds hsc48
          obtain ⟨roRest, hRoSplit⟩ := split_sizeClass_roTablesAt tierCEnframeStoreAddrs hsc48
            ((tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗ Rest)
          wp_if hlastEq
          · exfalso; have := hF.last_le_31
            have h0 : (BitVec.ofNat 64 g.lastIdx).toNat = 0 := by rw [hlastEq]; rfl
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0; omega
          · conv => arg 4; dsimp only [P, libcFreeReadPre]; rw [hRoSplit]
            wp_steps
            conv => arg 4; rw [← hRoSplit]
            refine SepWP.done rfl (by simp [hrun])
              ⟨⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [CalleeSaved22_28, calleeSavedVRegs]⟩,
                by simp [hx0], by simp [hx2], ?_, by simp [hx5], by simp [hx9], by simp [hx19], by simp [hx20]⟩, Entails.refl _⟩
            simp [hStride, sc16_ubfiz_shl4 hsc48]
      · exfalso
        have hFalse := maplen_shr4_sub1_ult_false hMapPos hMap48 hTot27 hMapOff
        revert hFalse hhs; bv_robdd

private theorem libcFree_canaries_ok [RlpTierCHeapPlaced] {b : BitVec 64} (hb : b = tierCFreePl24.base)
    {st : MallocngSt} {g : GroupDesc} {idx : Nat} {p : BitVec 64} {n effCost : Nat}
    (hF : LiveUserBlockFacts st g idx p n effCost) (Rest : SepProp)
    {s6 : State} (hpc : s6.pc = b + 0x1bc#64) (hrun : s6.status = .Running)
    (hx0 : s6.readReg64 .x0 = p)
    (hx2 : s6.readReg64 .x2 = BitVec.ofNat 64 ((g.slotEnd idx).toNat - (p.toNat + n)))
    (hx4 : s6.readReg64 .x4 = g.slotEnd idx)
    (hx53 : s6.readReg64 .x5 + s6.readReg64 .x3 = g.slotEnd idx)
    (hx9 : s6.readReg64 .x9 = BitVec.ofNat 64 g.lastIdx)
    (hx19 : s6.readReg64 .x19 = g.metaPtr)
    (hx20 : s6.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) :
    let P := libcFreeReadPre tierCEnframeStoreAddrs st Rest
    SepWP (tierCFreePC24.rebase b (fun _ => none)) (b + 0x200#64) s6 P
      (sepPost (fun s7 => LibcFreeReadPres s6 s7 ∧ s7.readReg64 .x0 = p ∧
        s7.readReg64 .x9 = BitVec.ofNat 64 g.lastIdx ∧
        s7.readReg64 .x19 = g.metaPtr ∧
        s7.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) P) (fun _ => ⌜False⌝) := by
  intro P
  subst b
  have ⟨_, _, _, _, _, hEnd48⟩ := hF.stride_bounds
  have hP48 := hF.p_add_n_48
  have hPLeEnd := hF.p_add_n_le_end
  have hEndSubP : g.slotEnd idx - p = BitVec.ofNat 64 (n + ((g.slotEnd idx).toNat - (p.toNat + n))) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hEndSubRes :
      g.slotEnd idx - BitVec.ofNat 64 ((g.slotEnd idx).toNat - (p.toNat + n)) = p + BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    have hLe : BitVec.ofNat 64 ((g.slotEnd idx).toNat - (p.toNat + n)) ≤ g.slotEnd idx := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_sub_of_le hLe, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  wp_steps
  wp_if hhs
  · wp_step
    conv => arg 4; dsimp only [P, libcFreeReadPre]; rw [hF.focus_end_req]
    wp_step; wp_step
    conv => arg 4; rw [← hF.focus_end_req, hF.focus_slot_end]
    wp_steps
    conv => arg 4; rw [← hF.focus_slot_end]
    refine SepWP.done rfl (by simp [hrun])
      ⟨⟨⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [CalleeSaved22_28, calleeSavedVRegs]⟩,
        by simp [hx0], by simp [hx9], by simp [hx19], by simp [hx20]⟩, Entails.refl _⟩
  · exfalso
    have hMod1 : (BitVec.ofNat 64 (n + ((g.slotEnd idx).toNat - (p.toNat + n)))).toNat =
        n + ((g.slotEnd idx).toNat - (p.toNat + n)) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hMod2 : (BitVec.ofNat 64 ((g.slotEnd idx).toNat - (p.toNat + n))).toNat =
        (g.slotEnd idx).toNat - (p.toNat + n) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    revert hhs
    simp [BitVec.ule, hMod1, hMod2]

private theorem sepWP_chain_read {prog : Program} {tgt : BitVec 64} {s0 s : State}
    {P : SepProp} {Q : State → Prop}
    (hpres : LibcFreeReadPres s0 s)
    (h : SepWP prog tgt s P (sepPost (fun sf => LibcFreeReadPres s sf ∧ Q sf) P) (fun _ => ⌜False⌝)) :
    SepWP prog tgt s P (sepPost (fun sf => LibcFreeReadPres s0 sf ∧ Q sf) P) (fun _ => ⌜False⌝) :=
  SepWP.mono h fun _ _ _ _ ⟨⟨hf, hq⟩, he⟩ => ⟨⟨libcFreeReadPres_trans hpres hf, hq⟩, he⟩

private theorem libcFree_trailer5_ok [RlpTierCHeapPlaced] {b : BitVec 64} (hb : b = tierCFreePl24.base)
    {st : MallocngSt} {g : GroupDesc} {idx : Nat} {p : BitVec 64} {n effCost : Nat}
    (hF : LiveUserBlockFacts st g idx p n effCost)
    (hGe5 : 5 ≤ (g.slotEnd idx).toNat - (p.toNat + n)) (Rest : SepProp)
    {s5' : State} (hpc : s5'.pc = b + 0x344#64) (hrun : s5'.status = .Running)
    (hx0 : s5'.readReg64 .x0 = p) (hx4 : s5'.readReg64 .x4 = g.slotEnd idx)
    (hx53 : s5'.readReg64 .x5 + s5'.readReg64 .x3 = g.slotEnd idx)
    (hx7 : s5'.readReg64 .x7 = 5#64)
    (hx9 : s5'.readReg64 .x9 = BitVec.ofNat 64 g.lastIdx)
    (hx19 : s5'.readReg64 .x19 = g.metaPtr)
    (hx20 : s5'.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) :
    let P := libcFreeReadPre tierCEnframeStoreAddrs st Rest
    SepWP (tierCFreePC24.rebase b (fun _ => none)) (b + 0x200#64) s5' P
      (sepPost (fun s7 => LibcFreeReadPres s5' s7 ∧ s7.readReg64 .x0 = p ∧
        s7.readReg64 .x9 = BitVec.ofNat 64 g.lastIdx ∧
        s7.readReg64 .x19 = g.metaPtr ∧
        s7.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) P) (fun _ => ⌜False⌝) := by
  intro P
  subst b
  have hRes31 := hF.reserved_lt_31
  wp_step; wp_step
  conv => arg 4; dsimp only [P, libcFreeReadPre]; rw [hF.focus_trailer5 hGe5]
  wp_steps
  have hZx : (BitVec.ofNat 32 ((g.slotEnd idx).toNat - (p.toNat + n))).zeroExtend 64 =
      BitVec.ofNat 64 ((g.slotEnd idx).toNat - (p.toNat + n)) := by
    generalize (g.slotEnd idx).toNat - (p.toNat + n) = res at hRes31 ⊢; bv_omega
  wp_if hhi
  · wp_step; wp_step
    conv => arg 4; rw [← hF.focus_trailer5 hGe5]
    refine sepWP_chain_read
      ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [CalleeSaved22_28, calleeSavedVRegs]⟩ ?_
    apply libcFree_canaries_ok rfl hF Rest
    · rfl
    · simp [hrun]
    · simp [hx0]
    · simp [wp_norm, arm64_norm]
    · simp [hx4]
    · simp [hx53]
    · simp [hx9]
    · simp [hx19]
    · simp [hx20]
  · exfalso
    revert hhi
    simp [hZx, BitVec.ult,
      Nat.mod_eq_of_lt (by omega : (g.slotEnd idx).toNat - (p.toNat + n) < 2 ^ 64)]
    omega

set_option maxRecDepth 20000 in
private theorem libcFree_nominal_ok [RlpTierCHeapPlaced] {b : BitVec 64} (hb : b = tierCFreePl24.base)
    {st : MallocngSt} {g : GroupDesc} {idx : Nat} {p : BitVec 64} {n effCost : Nat}
    (hF : LiveUserBlockFacts st g idx p n effCost) (Rest : SepProp)
    {s5 : State} (hpc : s5.pc = b + 0x320#64) (hrun : s5.status = .Running)
    (hx0 : s5.readReg64 .x0 = p)
    (hx2 : s5.readReg64 .x2 =
      (BitVec.ofNat 8 ((min ((g.slotEnd idx).toNat - (p.toNat + n)) 5 <<< 5) ||| idx)).zeroExtend 64)
    (hx3 : s5.readReg64 .x3 = BitVec.ofNat 64 g.stride) (hx5 : s5.readReg64 .x5 = g.mem)
    (hx9 : s5.readReg64 .x9 = BitVec.ofNat 64 g.lastIdx)
    (hx19 : s5.readReg64 .x19 = g.metaPtr)
    (hx20 : s5.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) :
    let P := libcFreeReadPre tierCEnframeStoreAddrs st Rest
    SepWP (tierCFreePC24.rebase b (fun _ => none)) (b + 0x200#64) s5 P
      (sepPost (fun s7 => LibcFreeReadPres s5 s7 ∧ s7.readReg64 .x0 = p ∧
        s7.readReg64 .x9 = BitVec.ofNat 64 g.lastIdx ∧
        s7.readReg64 .x19 = g.metaPtr ∧
        s7.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) P) (fun _ => ⌜False⌝) := by
  intro P
  subst b
  let res := (g.slotEnd idx).toNat - (p.toNat + n); let r5 := min res 5
  have hIdx31 : idx ≤ 31 := Nat.le_trans hF.idx_le_last hF.last_le_31
  have ⟨_, hHdrShr, hHdrUbfx, hHdrUle⟩ := hdrByte_extract r5 idx (Nat.min_le_right _ _) hIdx31
  have hIdxMask : (BitVec.ofNat 32 idx).zeroExtend 64 &&& 0xff#64 = BitVec.ofNat 64 idx := by
    rw [show BitVec.ofNat 64 idx = (BitVec.ofNat 32 idx).zeroExtend 64 by bv_omega]
    have hlt : (BitVec.ofNat 32 idx).ult 32#32 = true := by
      rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; change idx % 4294967296 < 32; omega
    revert hlt; bv_robdd
  have hSlotEnd : (g.mem + 16#64) +
      ((BitVec.ofNat 64 g.stride - 4#64) + BitVec.ofNat 64 idx * BitVec.ofNat 64 g.stride) = g.slotEnd idx := by
    have ⟨hStr16, _, _, _, hEndNat, hEnd48⟩ := hF.stride_bounds
    exact free_slotEnd_eq hStr16 hEnd48 (by rw [hEndNat, Nat.add_mul, Nat.one_mul]; omega)
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  have ⟨h9f1, h9f2, h9f3, hShr8⟩ := hdr8_ule_0x9f (BitVec.ofNat 8 ((r5 <<< 5) ||| idx))
  by_cases hLt5 : res < 5
  · have hr5Eq : r5 = res := Nat.min_eq_left (by omega)
    wp_if hls
    · refine sepWP_chain_read
        ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [CalleeSaved22_28, calleeSavedVRegs]⟩ ?_
      apply libcFree_canaries_ok rfl hF Rest
      · rfl
      · simp [hrun]
      · simp [hx0]
      · simp only [wp_norm, arm64_norm]; dsimp only [r5, res] at hHdrUbfx hr5Eq
        simpa [hr5Eq] using hHdrUbfx
      · simp [wp_norm, arm64_norm]
      · simp [wp_norm, arm64_norm, hSlotEnd]
      · simp [hx9]
      · simp [hx19]
      · simp [hx20]
    · exfalso; dsimp only [r5, res] at hHdrUle h9f1 h9f2 h9f3
      try rw [h9f3] at hls; try rw [h9f2] at hls; try rw [h9f1] at hls
      exact hls (hHdrUle.mpr (by omega))
  · have hGe5 : 5 ≤ res := by omega
    have hr5Eq : r5 = 5 := Nat.min_eq_right hGe5
    wp_if hls
    · exfalso; dsimp only [r5, res] at hHdrUle h9f1 h9f2 h9f3
      try rw [h9f3] at hls; try rw [h9f2] at hls; try rw [h9f1] at hls
      exact absurd (hHdrUle.mp hls) (by omega)
    · refine sepWP_chain_read
        ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp [CalleeSaved22_28, calleeSavedVRegs]⟩ ?_
      apply libcFree_trailer5_ok rfl hF hGe5 Rest
      · rfl
      · simp [hrun]
      · simp [hx0]
      · simp [wp_norm, arm64_norm]
      · simp [wp_norm, arm64_norm, hSlotEnd]
      · simp only [wp_norm, arm64_norm]; dsimp only [r5, res] at hShr8 hHdrShr hr5Eq
        rw [hShr8, hHdrShr, hr5Eq]; rfl
      · simp [hx9]
      · simp [hx19]
      · simp [hx20]

/-! ## Combined Non-Null Stage 1 -/

private theorem sepWP_bind_read {prog : Program} {mid tgt : BitVec 64} {s : State} {P : SepProp}
    {Q : State → Prop} {post : State → SepProp → Prop}
    (h1 : SepWP prog mid s P (sepPost Q P) (fun _ => ⌜False⌝))
    (h2 : ∀ s', s'.pc = mid → s'.status = .Running → Q s' → SepWP prog tgt s' P post (fun _ => ⌜False⌝)) :
    SepWP prog tgt s P post (fun _ => ⌜False⌝) :=
  SepWP.seq h1 fun s' _ hpc hrun ⟨hq, hent⟩ => SepWP.weaken_pre hent (h2 s' hpc hrun hq)

set_option maxRecDepth 20000 in
/-- Combined Stage 1 (`+0x000` to `+0x200`) on non-null `p`: checks 16-byte alignment, spills the
    48-byte prologue frame (`x29, x30, x19, x20, x21`), and validates all group, `meta`, and canary
    invariants up to `b + 0x200#64`. -/
theorem libcFree_stage1_ok [RlpTierCHeapPlaced] {b : BitVec 64} (hb : b = tierCFreePl24.base)
    {st : MallocngSt} {g : GroupDesc} {idx : Nat} {p sp0 : BitVec 64} {n effCost : Nat}
    (hF : LiveUserBlockFacts st g idx p n effCost) (Rest : SepProp)
    {s0 : State} (hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hpc : s0.pc = b) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = p) (hsp0 : s0.sp = sp0) (hspAl0 : s0.spAligned = true) :
    SepWP (tierCFreePC24.rebase b (fun _ => none)) (b + 0x200#64) s0
      ((MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
        ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗ Rest) ∗ stackFrameAt sp0 272)
      (fun s7 P7 => ∃ w5 : BitVec 64,
        (P7 ⊢ MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
          ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗ Rest ∗
          stackFrameAt (sp0 - 48#64) 224 ∗ LibcFreeSpillSlots sp0 s0 w5) ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s7.mem ∧
        s7.physMemAvail = s0.physMemAvail ∧ s7.mem.perm = s0.mem.perm ∧ s7.brk = s0.brk ∧
        MallocngProcPreserved s0 s7 ∧
        s7.sp = sp0 - 48#64 ∧ s7.spAligned = true ∧
        CalleeSaved22_28 s0 s7 ∧
        s7.readReg64 .x0 = p ∧
        s7.readReg64 .x9 = BitVec.ofNat 64 g.lastIdx ∧
        s7.readReg64 .x19 = g.metaPtr ∧
        s7.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64)
      (fun _ => ⌜False⌝) := by
  subst b
  have hpNe0 : p ≠ 0#64 := hF.p_ne_zero
  have hAnd15 := hF.p_and_15
  apply SepWP.weaken_pre (sepConj_mono_right (stackFrameAt_272_split_48 sp0))
  simp only [sepExists_sepConj_right]
  apply SepWP.exists_elim; intro w0; apply SepWP.exists_elim; intro w1
  apply SepWP.exists_elim; intro w2; apply SepWP.exists_elim; intro w3
  apply SepWP.exists_elim; intro w4; apply SepWP.exists_elim; intro w5
  have ha1 : sp0 + (-48#64) = sp0 - 48#64 := by bv_arith
  have ha2 : sp0 - 48#64 + 8#64 = sp0 - 40#64 := by bv_arith
  have ha3 : sp0 - 48#64 + 16#64 = sp0 - 32#64 := by bv_arith
  have ha4 : sp0 - 32#64 + 8#64 = sp0 - 24#64 := by bv_arith
  have ha5 : sp0 - 48#64 + 32#64 = sp0 - 16#64 := by bv_arith
  have hspAl0' : (sp0 &&& 15#64 == 0#64) = true := by simpa [State.spAligned, hsp0] using hspAl0
  have hspAl48 : ((sp0 - 48#64) &&& 15#64 == 0#64) = true := by revert hspAl0'; bv_robdd
  wp_step; wp_step; wp_step
  wp_stp64_cl m1 hm1 hcl0 hcl1; wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  wp_str64_cl m3 hm3 hcl2 hcl3
  let R1 := Rest ∗ stackFrameAt (sp0 - 48#64) 224 ∗ LibcFreeSpillSlots sp0 s0 w5
  have hPreEq :
      ((MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
        ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗ Rest) ∗
        stackFrameAt (sp0 - 48#64) 224 ∗
        ((sp0 - 48#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
        ((sp0 - 40#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
        ((sp0 - 32#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
        ((sp0 - 24#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
        ((sp0 - 16#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
        ((sp0 - 8#64) ↦₆₄ w5)) =
      libcFreeReadPre tierCEnframeStoreAddrs st R1 := by
    dsimp only [libcFreeReadPre, R1, LibcFreeSpillSlots]; ac_rfl
  rw [hPreEq]
  refine sepWP_bind_read
    (libcFree_hdr_ok rfl hF R1 (by simp [arm64_norm]) (by simp [arm64_norm, hrun]) (by simpa [arm64_norm] using hx0)) ?_
  rintro s2 hpc2 hrun2 ⟨hp12, hx0_2, hx2_2, hx4_2, hx20_2⟩
  refine sepWP_bind_read (libcFree_meta_ok rfl hF R1 hpc2 hrun2 hx0_2 hx2_2 hx4_2 hx20_2) ?_
  rintro s3 hpc3 hrun3 ⟨hp23, hx0_3, hx2_3, hx4_3, hx5_3, hx7_3, hx9_3, hx19_3, hx20_3⟩
  refine sepWP_bind_read (libcFree_sc_ok rfl hF R1 hpc3 hrun3 hx0_3 hx2_3 hx4_3 hx5_3 hx7_3 hx9_3 hx19_3 hx20_3) ?_
  rintro s4 hpc4 hrun4 ⟨hp34, hx0_4, hx2_4, hx4_4, hx5_4, hx7_4, hx8_4, hx9_4, hx19_4, hx20_4⟩
  refine sepWP_bind_read (libcFree_stride_ok rfl hF R1 hpc4 hrun4 hx0_4 hx2_4 hx4_4 hx5_4 hx7_4 hx8_4 hx9_4 hx19_4 hx20_4) ?_
  rintro s5 hpc5 hrun5 ⟨hp45, hx0_5, hx2_5, hx3_5, hx5_5, hx9_5, hx19_5, hx20_5⟩
  refine SepWP.mono (libcFree_nominal_ok rfl hF R1 hpc5 hrun5 hx0_5 hx2_5 hx3_5 hx5_5 hx9_5 hx19_5 hx20_5) ?_
  rintro s7 P7 _ _ ⟨⟨hp57, hx0_7, hx9_7, hx19_7, hx20_7⟩, hent7⟩
  have ⟨hphys7, hmem7, hbrk7, hproc7, hsp7, hspAl7, hcs7⟩ :=
    libcFreeReadPres_trans hp12 (libcFreeReadPres_trans hp23
      (libcFreeReadPres_trans hp34 (libcFreeReadPres_trans hp45 hp57)))
  refine ⟨w5, hent7, hmem7 ▸ hcl3, hphys7, ?_, hbrk7, ?_, ?_, ?_, ?_, hx0_7, hx9_7, hx19_7, hx20_7⟩
  · rw [hmem7]; exact hm3.trans (hm2.trans hm1)
  · exact procPreserved_trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩ hproc7
  · simpa [arm64_norm, hsp0] using hsp7
  · rw [hspAl7]; simpa [State.spAligned, arm64_norm, hsp0] using hspAl48
  · refine calleeSaved22_28_trans ?_ hcs7
    exact ⟨by simp [arm64_norm], by simp [arm64_norm], by simp [arm64_norm], by simp [arm64_norm],
           by simp [arm64_norm], by simp [arm64_norm], by simp [arm64_norm], by simp [calleeSavedVRegs]⟩

end CaseStudies.AlloyRlp.Proofs.TierCFree
