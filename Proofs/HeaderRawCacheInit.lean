module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- State and ownership at the first immediate-item header, after the real
32-slot stack-cache initialization. Unused slots need no fixed values. -/
def rawCachePost (s0 sf : State) (Q : SepProp) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
  sf.readReg64 .x1 = s0.readReg64 .x1 ∧ sf.readReg64 .x2 = s0.readReg64 .x2 ∧
  sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
  sf.readReg64 .x22 = 0#64 ∧ sf.readReg64 .x8 = s0.readReg64 .x24 ∧
  sf.readReg64 .x10 = s0.sp + 16#64 ∧ sf.readReg64 .x13 = s0.readReg64 .x19 ∧
  sf.readReg64 .x11 = 4294967223#64 ∧ sf.readReg64 .x12 = 4294967287#64 ∧
  sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x29 = s0.readReg64 .x29 ∧
  sf.readReg64 .lr = s0.readReg64 .lr ∧
  sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
  sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
  sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
  calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf ∧
  (Q ⊢ memRegion (s0.sp + 16#64) 512)

/-- The full initialization block is proved for every nonempty list payload,
independently of its bytes or item count, with only its 512-byte cache owned. -/
theorem raw_cache_init [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl16.base + 408#64) (hrun : s0.status = .Running)
    (hsp_align : (s0.sp &&& 15#64 == 0#64) = true)
    (hsize : s0.readReg64 .x24 ≠ 0#64) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 592#64) s0 (memRegion (s0.sp + 16#64) 512)
      (rawCachePost s0) := by
  have hsizeExec : (s0.readReg64 .x24 == 0#64) = false := by bv_arith
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  apply SepWP.last_region (s0.sp + 520#64)
  apply SepWP.head_region (s0.sp + 512#64) 16 8
  apply SepWP.head_region (s0.sp + 504#64) 24 16
  apply SepWP.head_region (s0.sp + 496#64) 32 24
  apply SepWP.head_region (s0.sp + 488#64) 40 32
  apply SepWP.head_region (s0.sp + 480#64) 48 40
  apply SepWP.head_region (s0.sp + 472#64) 56 48
  apply SepWP.head_region (s0.sp + 464#64) 64 56
  apply SepWP.head_region (s0.sp + 456#64) 72 64
  apply SepWP.head_region (s0.sp + 448#64) 80 72
  apply SepWP.head_region (s0.sp + 440#64) 88 80
  apply SepWP.head_region (s0.sp + 432#64) 96 88
  apply SepWP.head_region (s0.sp + 424#64) 104 96
  apply SepWP.head_region (s0.sp + 416#64) 112 104
  apply SepWP.head_region (s0.sp + 408#64) 120 112
  apply SepWP.head_region (s0.sp + 400#64) 128 120
  apply SepWP.head_region (s0.sp + 392#64) 136 128
  apply SepWP.head_region (s0.sp + 384#64) 144 136
  apply SepWP.head_region (s0.sp + 376#64) 152 144
  apply SepWP.head_region (s0.sp + 368#64) 160 152
  apply SepWP.head_region (s0.sp + 360#64) 168 160
  apply SepWP.head_region (s0.sp + 352#64) 176 168
  apply SepWP.head_region (s0.sp + 344#64) 184 176
  apply SepWP.head_region (s0.sp + 336#64) 192 184
  apply SepWP.head_region (s0.sp + 328#64) 200 192
  apply SepWP.head_region (s0.sp + 320#64) 208 200
  apply SepWP.head_region (s0.sp + 312#64) 216 208
  apply SepWP.head_region (s0.sp + 304#64) 224 216
  apply SepWP.head_region (s0.sp + 296#64) 232 224
  apply SepWP.head_region (s0.sp + 288#64) 240 232
  apply SepWP.head_region (s0.sp + 280#64) 248 240
  apply SepWP.head_region (s0.sp + 272#64) 256 248
  apply SepWP.head_region (s0.sp + 264#64) 264 256
  apply SepWP.head_region (s0.sp + 256#64) 272 264
  apply SepWP.head_region (s0.sp + 248#64) 280 272
  apply SepWP.head_region (s0.sp + 240#64) 288 280
  apply SepWP.head_region (s0.sp + 232#64) 296 288
  apply SepWP.head_region (s0.sp + 224#64) 304 296
  apply SepWP.head_region (s0.sp + 216#64) 312 304
  apply SepWP.head_region (s0.sp + 208#64) 320 312
  apply SepWP.head_region (s0.sp + 200#64) 328 320
  apply SepWP.head_region (s0.sp + 192#64) 336 328
  apply SepWP.head_region (s0.sp + 184#64) 344 336
  apply SepWP.head_region (s0.sp + 176#64) 352 344
  apply SepWP.head_region (s0.sp + 168#64) 360 352
  apply SepWP.head_region (s0.sp + 160#64) 368 360
  apply SepWP.head_region (s0.sp + 152#64) 376 368
  apply SepWP.head_region (s0.sp + 144#64) 384 376
  apply SepWP.head_region (s0.sp + 136#64) 392 384
  apply SepWP.head_region (s0.sp + 128#64) 400 392
  apply SepWP.head_region (s0.sp + 120#64) 408 400
  apply SepWP.head_region (s0.sp + 112#64) 416 408
  apply SepWP.head_region (s0.sp + 104#64) 424 416
  apply SepWP.head_region (s0.sp + 96#64) 432 424
  apply SepWP.head_region (s0.sp + 88#64) 440 432
  apply SepWP.head_region (s0.sp + 80#64) 448 440
  apply SepWP.head_region (s0.sp + 72#64) 456 448
  apply SepWP.head_region (s0.sp + 64#64) 464 456
  apply SepWP.head_region (s0.sp + 56#64) 472 464
  apply SepWP.head_region (s0.sp + 48#64) 480 472
  apply SepWP.head_region (s0.sp + 40#64) 488 480
  apply SepWP.head_region (s0.sp + 32#64) 496 488
  apply SepWP.head_region (s0.sp + 24#64) 504 496
  apply SepWP.head_region (s0.sp + 16#64) 512 504
  unfold rawCachePost MallocngProcPreserved
  simp only [wp_norm]
  wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
