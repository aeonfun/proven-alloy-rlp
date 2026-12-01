/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedEnframe
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedAccounting
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

private theorem enframe_slot_bytes_wf (val : BitVec 64 → BitVec 8) (pg : GroupDesc)
    (pIdx off sc cnt' : Nat) (m : BitVec 64) (actB : BitVec 8) (bs2 bs3 bs' : List (BitVec 8))
    (hcnt2 : 2 ≤ cnt') (hFit : 16 * off + 16 + cnt' * slotStride sc ≤ pg.stride) (hStrHi : pg.stride ≤ 65524)
    (hSbEnd : (pg.slotStart pIdx - 4#64) + BitVec.ofNat 64 pg.stride = pg.slotEnd pIdx)
    (hSbMb4 : (pg.slotStart pIdx - 4#64) + BitVec.ofNat 64 (16 * off + 4) = pg.slotStart pIdx + BitVec.ofNat 64 (16 * off))
    (hbs2L : bs2.length = pg.stride + 1) (hbs2_0 : bs2.getD 0 0#8 = 0#8) (hbs2_off : bs2.getD (16 * off) 0#8 = 0#8)
    (hbs2_2 : bs2.getD (16 * off + 2) 0#8 = (unpack16 (BitVec.ofNat 16 (((pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)).toNat - pg.storage.toNat) / 16))).getD 0 0#8)
    (hbs2_3 : bs2.getD (16 * off + 3) 0#8 = (unpack16 (BitVec.ofNat 16 (((pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)).toNat - pg.storage.toNat) / 16))).getD 1 0#8)
    (hbs2_end : bs2.getD pg.stride 0#8 = 0#8) (hbs3L : bs3.length = bs2.length)
    (hbs3_1 : bs3.getD (16 * off + 1) 0#8 = BitVec.ofNat 8 ((6 <<< 5) ||| pIdx))
    (hbs3_out : ∀ idx, idx ≠ 16 * off + 1 → bs3.getD idx 0#8 = bs2.getD idx 0#8)
    (hbs'L : bs'.length = bs3.length)
    (hbs'Z : ∀ j, 0 ≤ j → j ≤ cnt' → bs'.getD (16 * off + 16 + j * slotStride sc) 0#8 = 0#8)
    (hbs'Out : ∀ idx, (∀ j, 0 ≤ j → j ≤ cnt' → idx ≠ 16 * off + 16 + j * slotStride sc) → bs'.getD idx 0#8 = bs3.getD idx 0#8) :
    let slotBase := pg.slotStart pIdx - 4#64; let mb := pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)
    let slotBs' := replaceSlice bs' (16 * off + 4) (unpack64 m ++ [actB]); let lastIdx := cnt' - 1
    slotBs'.length = pg.stride + 1 ∧ writeBytesToMap val slotBase slotBs' slotBase = 0#8 ∧
    writeBytesToMap val slotBase slotBs' (pg.slotEnd pIdx) = 0#8 ∧ writeBytesToMap val slotBase slotBs' (mb - 4#64) = 0#8 ∧
    writeBytesToMap val slotBase slotBs' (mb - 3#64) = BitVec.ofNat 8 ((6 <<< 5) ||| pIdx) ∧
    readBytesFromMap (writeBytesToMap val slotBase slotBs') (mb - 2#64) 2 = unpack16 (BitVec.ofNat 16 ((mb.toNat - pg.storage.toNat) / 16)) ∧
    readBytesFromMap (writeBytesToMap val slotBase slotBs') mb 8 = unpack64 m ∧ writeBytesToMap val slotBase slotBs' (mb + 8#64) = actB ∧
    writeBytesToMap val slotBase slotBs' (mb + BitVec.ofNat 64 (12 + (lastIdx + 1) * slotStride sc)) = 0#8 ∧
    (∀ idx : Nat, idx < lastIdx + 1 → writeBytesToMap val slotBase slotBs' (mb + BitVec.ofNat 64 (12 + idx * slotStride sc)) = 0#8) := by
  intro slotBase mb slotBs' lastIdx
  have hSbMb4' : slotBase + BitVec.ofNat 64 (16 * off + 4) = mb := hSbMb4; have hu64L : (unpack64 m).length = 8 := rfl
  have hSub9L : (unpack64 m ++ [actB]).length = 9 := by simp [hu64L]
  have hLen' : bs'.length = pg.stride + 1 := hbs'L.trans (hbs3L.trans hbs2L)
  have hFit9 : (16 * off + 4) + (unpack64 m ++ [actB]).length ≤ bs'.length := by rw [hSub9L, hLen']; omega
  have hSlotL : slotBs'.length = pg.stride + 1 := (replaceSlice_length hFit9).trans hLen'
  have hSlot64 : slotBs'.length ≤ 2 ^ 64 := by rw [hSlotL]; omega
  have hPre : ∀ idx, idx < 16 * off + 4 → slotBs'.getD idx 0#8 = bs3.getD idx 0#8 := fun idx hi =>
    (replaceSlice_getD_out hFit9 (Or.inl hi)).trans (hbs'Out idx (fun _ _ _ => by omega))
  have hEndZ : slotBs'.getD pg.stride 0#8 = 0#8 := by
    rw [replaceSlice_getD_out hFit9 (Or.inr (by rw [hSub9L]; omega))]
    by_cases hHit : ∃ j, 0 ≤ j ∧ j ≤ cnt' ∧ pg.stride = 16 * off + 16 + j * slotStride sc
    · obtain ⟨j, hj0, hj1, hEq⟩ := hHit; rw [hEq]; exact hbs'Z j hj0 hj1
    · rw [hbs'Out _ (fun j hj0 hj1 hEq => hHit ⟨j, hj0, hj1, hEq⟩), hbs3_out _ (by omega), hbs2_end]
  have hZeroAt : ∀ j, j ≤ cnt' → writeBytesToMap val slotBase slotBs' (mb + BitVec.ofNat 64 (12 + j * slotStride sc)) = 0#8 := fun j hj => by
    have hjLe : j * slotStride sc ≤ cnt' * slotStride sc := Nat.mul_le_mul_right _ hj
    have hAd : mb + BitVec.ofNat 64 (12 + j * slotStride sc) = slotBase + BitVec.ofNat 64 (16 * off + 16 + j * slotStride sc) := by
      rw [← hSbMb4', BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [hAd, writeBytesToMap_getD val slotBase slotBs' (by rw [hSlotL]; omega) hSlot64,
        replaceSlice_getD_out hFit9 (Or.inr (by rw [hSub9L]; omega)), hbs'Z j (Nat.zero_le _) hj]
  refine ⟨hSlotL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := writeBytesToMap_getD val slotBase slotBs' (i := 0) (by rw [hSlotL]; omega) hSlot64
    rw [BitVec.add_zero, hPre 0 (by omega), hbs3_out 0 (by omega), hbs2_0] at h0; exact h0
  · rw [← hSbEnd, writeBytesToMap_getD val slotBase slotBs' (by rw [hSlotL]; omega) hSlot64, hEndZ]
  · have ha : mb - 4#64 = slotBase + BitVec.ofNat 64 (16 * off) := by rw [← hSbMb4', BitVec.ofNat_add, ← BitVec.add_assoc]; exact BitVec.add_sub_cancel _ _
    rw [ha, writeBytesToMap_getD val slotBase slotBs' (by rw [hSlotL]; omega) hSlot64, hPre _ (by omega), hbs3_out _ (by omega), hbs2_off]
  · have ha : mb - 3#64 = slotBase + BitVec.ofNat 64 (16 * off + 1) := by
      rw [← hSbMb4', show 16 * off + 4 = (16 * off + 1) + 3 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]; exact BitVec.add_sub_cancel _ _
    rw [ha, writeBytesToMap_getD val slotBase slotBs' (by rw [hSlotL]; omega) hSlot64, hPre _ (by omega), hbs3_1]
  · have ha : mb - 2#64 = slotBase + BitVec.ofNat 64 (16 * off + 2) := by
      rw [← hSbMb4', show 16 * off + 4 = (16 * off + 2) + 2 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]; exact BitVec.add_sub_cancel _ _
    let u16 := BitVec.ofNat 16 ((mb.toNat - pg.storage.toNat) / 16); have hu16L : (unpack16 u16).length = 2 := rfl
    rw [ha]; change readBytesFromMap _ _ (unpack16 u16).length = unpack16 u16
    refine readBytesFromMap_sub_writeBytesToMap val slotBase slotBs' (unpack16 u16) (by rw [hu16L, hSlotL]; omega) hSlot64 ?_
    intro j hj; rw [hu16L] at hj; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [Nat.add_zero, hPre _ (by omega), hbs3_out _ (by omega)]; exact hbs2_2
    · rw [show 16 * off + 2 + 1 = 16 * off + 3 by omega, hPre _ (by omega), hbs3_out _ (by omega)]; exact hbs2_3
  · rw [← hSbMb4']; change readBytesFromMap _ _ (unpack64 m).length = unpack64 m
    refine readBytesFromMap_sub_writeBytesToMap val slotBase slotBs' (unpack64 m) (by rw [hu64L, hSlotL]; omega) hSlot64 ?_
    intro j hj; rw [hu64L] at hj
    rw [show slotBs'.getD (16 * off + 4 + j) 0#8 = (unpack64 m ++ [actB]).getD j 0#8 from replaceSlice_getD_in hFit9 (by rw [hSub9L]; omega),
        List.getD, List.getD, List.getElem?_append_left (by rw [hu64L]; exact hj)]
  · have ha : mb + 8#64 = slotBase + BitVec.ofNat 64 (16 * off + 4 + 8) := by rw [← hSbMb4', BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha, writeBytesToMap_getD val slotBase slotBs' (by rw [hSlotL]; omega) hSlot64,
        show slotBs'.getD (16 * off + 4 + 8) 0#8 = (unpack64 m ++ [actB]).getD 8 0#8 from replaceSlice_getD_in hFit9 (by rw [hSub9L]; omega)]; rfl
  · rw [show lastIdx + 1 = cnt' by omega]; exact hZeroAt cnt' (Nat.le_refl _)
  · intro idx hidx; exact hZeroAt idx (by omega)

/-- Translate bytes established by the real enframe path plus the actual
publication header into the concrete nested-group invariant. -/
theorem tierCNestedEnframeBytes_published (val : BitVec 64 → BitVec 8) (pg : GroupDesc)
    (pIdx off sc cnt : Nat) (m : BitVec 64) (actB : BitVec 8) (bs : List (BitVec 8))
    (hb : TierCNestedEnframeBytes pg pIdx off sc cnt bs)
    (hcnt : 2 ≤ cnt) (hFit : 16 * off + 16 + cnt * slotStride sc ≤ pg.stride)
    (hHi : pg.stride ≤ 65524) :
    let slotBase := pg.slotStart pIdx - 4#64
    let mb := pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)
    let after := replaceSlice bs (16 * off + 4) (unpack64 m ++ [actB])
    after.length = pg.stride + 1 ∧ writeBytesToMap val slotBase after slotBase = 0#8 ∧
    writeBytesToMap val slotBase after (pg.slotEnd pIdx) = 0#8 ∧
    writeBytesToMap val slotBase after (mb - 4#64) = 0#8 ∧
    writeBytesToMap val slotBase after (mb - 3#64) = BitVec.ofNat 8 ((6 <<< 5) ||| pIdx) ∧
    readBytesFromMap (writeBytesToMap val slotBase after) (mb - 2#64) 2 =
      unpack16 (BitVec.ofNat 16 ((mb.toNat - pg.storage.toNat) / 16)) ∧
    readBytesFromMap (writeBytesToMap val slotBase after) mb 8 = unpack64 m ∧
    writeBytesToMap val slotBase after (mb + 8#64) = actB ∧
    writeBytesToMap val slotBase after (mb + BitVec.ofNat 64 (12 + cnt * slotStride sc)) = 0#8 ∧
    (∀ idx, idx < cnt → writeBytesToMap val slotBase after
      (mb + BitVec.ofNat 64 (12 + idx * slotStride sc)) = 0#8) := by
  have hEnd : (pg.slotStart pIdx - 4#64) + BitVec.ofNat 64 pg.stride = pg.slotEnd pIdx := by
    unfold GroupDesc.slotEnd
    bv_omega
  have hMb : (pg.slotStart pIdx - 4#64) + BitVec.ofNat 64 (16 * off + 4) =
      pg.slotStart pIdx + BitVec.ofNat 64 (16 * off) := by bv_omega
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ cnt)] using
    enframe_slot_bytes_wf val pg pIdx off sc cnt m actB bs bs bs hcnt hFit hHi hEnd hMb
      hb.length hb.start hb.marker hb.offset0 hb.offset1 hb.end_ rfl hb.tag
      (fun _ _ => rfl) rfl (fun j _ hj => hb.markers j hj) (fun _ _ => rfl)

end CaseStudies.AlloyRlp.Proofs
