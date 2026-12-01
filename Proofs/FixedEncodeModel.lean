module

public import CaseStudies.AlloyRlp.Proofs.TierCMemcpy
public import CaseStudies.AlloyRlp.Proofs.U64EncodeModel
public import CaseStudies.AlloyRlp.Proofs.BytesEncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

theorem fixed_copy (old src : List (BitVec 8)) (hold : old.length = 12)
    (hsrc : src.length = 11) (b : BitVec 8) :
    ByteSlice.write32
      (ByteSlice.write64 (ByteSlice.write8 old 0 b) 1 (ByteSlice.readLE src 0 8))
      8 (pack32 (src.getD 7 0#8) (src.getD 8 0#8) (src.getD 9 0#8) (src.getD 10 0#8)) = b :: src := by
  apply ByteSlice.ext_getD (by byte_region_len)
  intro i hi
  have hlen : (ByteSlice.write32
      (ByteSlice.write64 (ByteSlice.write8 old 0 b) 1 (ByteSlice.readLE src 0 8))
      8 (pack32 (src.getD 7 0#8) (src.getD 8 0#8) (src.getD 9 0#8) (src.getD 10 0#8))).length = 12 := by byte_region_len
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (disch := byte_region_len) only [ByteSlice.getD_write32, ByteSlice.getD_write64,
      ByteSlice.getD_write8]
    simp
  all_goals
    first
    | rfl
    | (simpa using ByteSlice.extractLsb'_readLE src 0 8 0)
    | (simpa using ByteSlice.extractLsb'_readLE src 0 8 1)
    | (simpa using ByteSlice.extractLsb'_readLE src 0 8 2)
    | (simpa using ByteSlice.extractLsb'_readLE src 0 8 3)
    | (simpa using ByteSlice.extractLsb'_readLE src 0 8 4)
    | (simpa using ByteSlice.extractLsb'_readLE src 0 8 5)
    | (simpa using ByteSlice.extractLsb'_readLE src 0 8 6)
    | (simpa using ByteSlice.extractLsb'_pack32 (src.getD 7 0#8) (src.getD 8 0#8)
        (src.getD 9 0#8) (src.getD 10 0#8) 0)
    | (simpa using ByteSlice.extractLsb'_pack32 (src.getD 7 0#8) (src.getD 8 0#8)
        (src.getD 9 0#8) (src.getD 10 0#8) 1)
    | (simpa using ByteSlice.extractLsb'_pack32 (src.getD 7 0#8) (src.getD 8 0#8)
        (src.getD 9 0#8) (src.getD 10 0#8) 2)
    | (simpa using ByteSlice.extractLsb'_pack32 (src.getD 7 0#8) (src.getD 8 0#8)
        (src.getD 9 0#8) (src.getD 10 0#8) 3)

end CaseStudies.AlloyRlp.Proofs
