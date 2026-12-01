module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawNoAlloc
public import CaseStudies.AlloyRlp.Proofs.HeaderRawCallSpec

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem raw_emptyList_resource_placed [RlpRawPlaced] (h : HeapContext)
    (tail initial : List UInt8)
    (resources : HeapContext → Nat → State → Prop) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawResourceSpec rawMpl h (192 :: tail) initial (decodeRawResult (192 :: tail)) resources)) := by
  dsimp only
  rw [raw_emptyList]
  wp_entry
  raw_args (192 :: tail)
  have hb : (192 :: tail).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (192 :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hge : (0#64).ule (BitVec.ofNat 64 (192 :: tail).length - 1#64) = true := by bv_arith
  refine raw_pure_record_lift h rawMpl a (192 :: tail) initial
    { kind := 1, consumed := 1 } 8 0 (raw_output_emptyList h _ a.output 1)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
  change SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) _ _ _ _
  raw_memory
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  wp_conv_pre =>
    simp only [show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (UInt8.toBitVec 192) + 64#32) &&&
      255#64 = 0#64 from by decide, BitVec.sub_zero,
      show ∀ n : BitVec 64, n - (n - 1#64) = 1#64 from by intro n; bv_arith]
  apply SepWP.last_region (a.sp - 136#64)
  apply SepWP.head_region (a.sp - 144#64) 16 8
  apply SepWP.head_region (a.sp - 152#64) 24 16
  apply SepWP.head_region (a.sp - 160#64) 32 24
  apply SepWP.head_region (a.sp - 168#64) 40 32
  apply SepWP.head_region (a.sp - 176#64) 48 40
  apply SepWP.head_region (a.sp - 184#64) 56 48
  apply SepWP.head_region (a.sp - 192#64) 64 56
  apply SepWP.head_region (a.sp - 200#64) 72 64
  apply SepWP.head_region (a.sp - 208#64) 80 72
  apply SepWP.head_region (a.sp - 216#64) 88 80
  apply SepWP.head_region (a.sp - 224#64) 96 88
  apply SepWP.head_region (a.sp - 232#64) 104 96
  apply SepWP.head_region (a.sp - 240#64) 112 104
  apply SepWP.head_region (a.sp - 248#64) 120 112
  apply SepWP.head_region (a.sp - 256#64) 128 120
  apply SepWP.head_region (a.sp - 264#64) 136 128
  apply SepWP.head_region (a.sp - 272#64) 144 136
  apply SepWP.head_region (a.sp - 280#64) 152 144
  apply SepWP.head_region (a.sp - 288#64) 160 152
  apply SepWP.head_region (a.sp - 296#64) 168 160
  apply SepWP.head_region (a.sp - 304#64) 176 168
  apply SepWP.head_region (a.sp - 312#64) 184 176
  apply SepWP.head_region (a.sp - 320#64) 192 184
  apply SepWP.head_region (a.sp - 328#64) 200 192
  apply SepWP.head_region (a.sp - 336#64) 208 200
  apply SepWP.head_region (a.sp - 344#64) 216 208
  apply SepWP.head_region (a.sp - 352#64) 224 216
  apply SepWP.head_region (a.sp - 360#64) 232 224
  apply SepWP.head_region (a.sp - 368#64) 240 232
  apply SepWP.head_region (a.sp - 376#64) 248 240
  apply SepWP.head_region (a.sp - 384#64) 256 248
  apply SepWP.head_region (a.sp - 392#64) 264 256
  apply SepWP.head_region (a.sp - 400#64) 272 264
  apply SepWP.head_region (a.sp - 408#64) 280 272
  apply SepWP.head_region (a.sp - 416#64) 288 280
  apply SepWP.head_region (a.sp - 424#64) 296 288
  apply SepWP.head_region (a.sp - 432#64) 304 296
  apply SepWP.head_region (a.sp - 440#64) 312 304
  apply SepWP.head_region (a.sp - 448#64) 320 312
  apply SepWP.head_region (a.sp - 456#64) 328 320
  apply SepWP.head_region (a.sp - 464#64) 336 328
  apply SepWP.head_region (a.sp - 472#64) 344 336
  apply SepWP.head_region (a.sp - 480#64) 352 344
  apply SepWP.head_region (a.sp - 488#64) 360 352
  apply SepWP.head_region (a.sp - 496#64) 368 360
  apply SepWP.head_region (a.sp - 504#64) 376 368
  apply SepWP.head_region (a.sp - 512#64) 384 376
  apply SepWP.head_region (a.sp - 520#64) 392 384
  apply SepWP.head_region (a.sp - 528#64) 400 392
  apply SepWP.head_region (a.sp - 536#64) 408 400
  apply SepWP.head_region (a.sp - 544#64) 416 408
  apply SepWP.head_region (a.sp - 552#64) 424 416
  apply SepWP.head_region (a.sp - 560#64) 432 424
  apply SepWP.head_region (a.sp - 568#64) 440 432
  apply SepWP.head_region (a.sp - 576#64) 448 440
  apply SepWP.head_region (a.sp - 584#64) 456 448
  apply SepWP.head_region (a.sp - 592#64) 464 456
  apply SepWP.head_region (a.sp - 600#64) 472 464
  apply SepWP.head_region (a.sp - 608#64) 480 472
  apply SepWP.head_region (a.sp - 616#64) 488 480
  apply SepWP.head_region (a.sp - 624#64) 496 488
  apply SepWP.head_region (a.sp - 632#64) 504 496
  apply SepWP.head_region (a.sp - 640#64) 512 504
  unfold rawRecordPurePost MallocngProcPreserved
  rw [raw_record_words]
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  rw [memRegion_split_sub a.sp 8192 7552 640,
      memRegion_split_sub a.sp 640 512 128,
      memRegion_split_sub a.sp 128 32 96,
      memRegion_split_sub a.sp 96 8 88,
      memRegion_split_sub a.sp 88 8 80,
      memRegion_split_sub a.sp 80 8 72,
      memRegion_split_sub a.sp 72 8 64,
      memRegion_split_sub a.sp 64 8 56,
      memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40,
      memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
  wp_done

/-- The previous raw empty-list theorem follows with its original resources. -/
theorem raw_emptyList_placed [RlpRawPlaced] (h : HeapContext)
    (tail initial : List UInt8) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h (192 :: tail) initial (decodeRawResult (192 :: tail)))) :=
  raw_emptyList_resource_placed h tail initial
    (fun h _ => TierCRawResourcesFit h (decodeRawResult (192 :: tail)).spans.length)

end CaseStudies.AlloyRlp.Proofs.Raw
