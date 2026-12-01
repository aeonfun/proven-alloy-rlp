module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorExecution
public import ProofLib.Invariant
import all Arm64.Trusted.ISA.Memory

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Retain every initially writable noncanonical protection bit pattern.
This relation concerns arbitrary W/WX/RWX bytes, without restricting memory. -/
def AppendKeepsWritable (m n : Memory) : Prop :=
  ∀ a p, m.perm a = some p → p ≠ Perm.rw → p.w = true → n.perm a = some p

namespace AppendKeepsWritable

theorem refl (m : Memory) : AppendKeepsWritable m m := fun _ _ hp _ _ => hp

theorem trans {m n k : Memory} (h : AppendKeepsWritable m n)
    (g : AppendKeepsWritable n k) : AppendKeepsWritable m k :=
  fun a p hp hn hw => g a p (h a p hp hn hw) hn hw

theorem of_perm {m n : Memory} (h : ∀ a, n.perm a = m.perm a) :
    AppendKeepsWritable m n := fun a _ hp _ _ => (h a).trans hp

/-- An owned RW or PROT_NONE range cannot contain a noncanonical writable byte. -/
theorem outside {m : Memory} {base : BitVec 64} {len : Nat}
    (hc : ∀ a, InRegion base len a →
      m.perm a = some Perm.rw ∨ m.perm a = some Perm.protNone)
    {a : BitVec 64} {p : Perm} (hp : m.perm a = some p)
    (hn : p ≠ Perm.rw) (hw : p.w = true) : ¬ InRegion base len a := by
  intro hi
  rcases hc a hi with hr | hr
  · exact hn (Option.some.inj (hp.symm.trans hr))
  · have he := Option.some.inj (hp.symm.trans hr)
    subst p
    cases hw

theorem mapZero (m : Memory) (base : BitVec 64) (len : Nat) :
    AppendKeepsWritable m (m.mapZero base len) := by
  intro a p hp _ _
  rw [Memory.perm_mapZero]
  simp [hp]

theorem unmapNonFrozen (m : Memory) (base : BitVec 64) (len : Nat)
    (hc : ∀ a, InRegion base len a →
      m.perm a = some Perm.rw ∨ m.perm a = some Perm.protNone) :
    AppendKeepsWritable m (m.unmapNonFrozen base len) := by
  intro a p hp hn hw
  have ho := outside hc hp hn hw
  rw [Memory.perm_unmapNonFrozen]
  change ¬ (a - base).toNat < len at ho
  simp only [decide_eq_false ho, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hp]

theorem setPermNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) (q : Perm)
    (hc : ∀ a, InRegion base len a →
      m.perm a = some Perm.rw ∨ m.perm a = some Perm.protNone) :
    AppendKeepsWritable m (m.setPermNonFrozen base len q) := by
  intro a p hp hn hw
  have ho := outside hc hp hn hw
  rw [Memory.perm_setPermNonFrozen]
  change ¬ (a - base).toNat < len at ho
  simp only [decide_eq_false ho, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hp]

end AppendKeepsWritable

/-- A proof-only dispatcher. Its guard has to be discharged at actual owned
syscall ranges; no unrestricted MallocngSvcValid claim is made for it. -/
noncomputable def appendWritableSvc (s : State) : State := by
  classical
  exact if AppendKeepsWritable s.mem (allocMallocng s).mem then allocMallocng s
    else s.setStatus (.Exception "noncanonical writable permission change")

theorem appendWritableSvc_eq {s : State}
    (h : AppendKeepsWritable s.mem (allocMallocng s).mem) :
    appendWritableSvc s = allocMallocng s := by
  classical
  simp [appendWritableSvc, h]

theorem appendWritableSvc_good {s : State}
    (hg : (appendWritableSvc s).status = .Running ∨
      (appendWritableSvc s).status = .OutOfMemory) :
    appendWritableSvc s = allocMallocng s := by
  classical
  by_cases h : AppendKeepsWritable s.mem (allocMallocng s).mem
  · exact appendWritableSvc_eq h
  · simp [appendWritableSvc, h, State.setStatus] at hg

theorem appendWritableSvc_keeps (s : State) :
    AppendKeepsWritable s.mem (appendWritableSvc s).mem := by
  classical
  unfold appendWritableSvc
  split
  · assumption
  · exact AppendKeepsWritable.refl _

theorem appendWritableSvc_phys (s : State) :
    physPlusRw (appendWritableSvc s) = physPlusRw s := by
  classical
  unfold appendWritableSvc
  split
  · exact physPlusRw_alloc s
  · rfl


namespace AppendKeepsWritable

theorem allPerm_canonical {m : Memory} {base : BitVec 64} {len : Nat}
    {q : Perm} (hq : q = Perm.rw ∨ q = Perm.protNone)
    (h : m.allPerm (· == some q) base len = true) :
    ∀ a, InRegion base len a → m.perm a = some Perm.rw ∨ m.perm a = some Perm.protNone := by
  intro a ha
  have he := (Memory.allPerm_iff ..).mp h (a - base).toNat ha
  have hab : base + BitVec.ofNat 64 (a - base).toNat = a := by bv_arith
  rw [hab, beq_iff_eq] at he
  rcases hq with rfl | rfl
  · exact Or.inl he
  · exact Or.inr he

theorem remapRw (m : Memory) (oldBase newBase : BitVec 64) (oldSize newSize : Nat)
    (hc : ∀ a, InRegion oldBase oldSize a →
      m.perm a = some Perm.rw ∨ m.perm a = some Perm.protNone)
    (hmap : (m.unmapNonFrozen oldBase oldSize).canMap newBase newSize = true) :
    AppendKeepsWritable m (m.remapRw oldBase oldSize newBase newSize) := by
  intro a p hp hn hw
  have ho := outside hc hp hn hw
  have hu := unmapNonFrozen m oldBase oldSize hc a p hp hn hw
  have hnw : ¬ InRegion newBase newSize a := by
    intro hi
    have hz := Memory.unmapped_of_canMap hmap hi
    rw [hu] at hz
    cases hz
  change ¬ (a - oldBase).toNat < oldSize at ho
  change ¬ (a - newBase).toNat < newSize at hnw
  rw [Memory.perm_remapRw_raw]
  simp only [hnw, ho, ↓reduceIte, hp]
  split <;> rfl

theorem execMunmap (s : State)
    (hc : ∀ a, InRegion (s.readReg64 .x0) (pageAlignUp (s.readReg64 .x1).toNat) a →
      s.mem.perm a = some Perm.rw ∨ s.mem.perm a = some Perm.protNone) :
    AppendKeepsWritable s.mem (Arm64.execMunmap s).mem := by
  unfold Arm64.execMunmap
  dsimp only
  repeat' split
  all_goals first
    | exact refl _
    | exact unmapNonFrozen _ _ _ hc

theorem execMprotect (s : State)
    (hc : ∀ a, InRegion (s.readReg64 .x0) (pageAlignUp (s.readReg64 .x1).toNat) a →
      s.mem.perm a = some Perm.rw ∨ s.mem.perm a = some Perm.protNone) :
    AppendKeepsWritable s.mem (Arm64.execMprotect s).mem := by
  unfold Arm64.execMprotect
  dsimp only
  repeat' split
  all_goals first
    | exact refl _
    | exact setPermNonFrozen _ _ _ _ hc

theorem execBrk (s : State)
    (h : s.readReg64 .x0 = 0#64 ∨ s.brk.toNat ≤ (s.readReg64 .x0).toNat) :
    AppendKeepsWritable s.mem (Arm64.execBrk s).mem := by
  have hpage : s.readReg64 .x0 ≠ 0#64 →
      pageAlignUp s.brk.toNat ≤ pageAlignUp (s.readReg64 .x0).toNat := by
    intro hn
    have he := h.resolve_left hn
    unfold pageAlignUp
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.add_le_add_right he _))
  unfold Arm64.execBrk
  dsimp only
  repeat' split
  all_goals first
    | exact refl _
    | exact mapZero _ _ _
    | (apply of_perm; intro a; change (s.mem.unmapWritable _ _).perm a = s.mem.perm a; rw [Memory.perm_unmapWritable];
       have he : pageAlignUp s.brk.toNat - pageAlignUp (s.readReg64 .x0).toNat = 0 := by
         have hn : s.readReg64 .x0 ≠ 0#64 := by intro hz; simp_all
         exact Nat.sub_eq_zero_of_le (hpage hn)
       simp only [he, Nat.not_lt_zero, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte])

theorem mapZero_protNone (m : Memory) (base : BitVec 64) (len : Nat)
    (hmap : m.canMap base len = true) :
    AppendKeepsWritable m ((m.mapZero base len).setPermNonFrozen base len Perm.protNone) := by
  intro a p hp hn hw
  have ho : ¬ InRegion base len a := by
    intro hi
    have hz := Memory.unmapped_of_canMap hmap hi
    rw [hp] at hz
    cases hz
  change ¬ (a - base).toNat < len at ho
  rw [Memory.perm_setPermNonFrozen, Memory.perm_mapZero]
  simp only [ho, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hp]

theorem fixedMap (m : Memory) (base : BitVec 64) (len : Nat)
    (hc : ∀ a, InRegion base len a →
      m.perm a = some Perm.rw ∨ m.perm a = some Perm.protNone) :
    AppendKeepsWritable m (((m.unmapNonFrozen base len).mapZero base len).setPermNonFrozen
      base len Perm.protNone) := by
  intro a p hp hn hw
  have ho := outside hc hp hn hw
  change ¬ (a - base).toNat < len at ho
  rw [Memory.perm_setPermNonFrozen, Memory.perm_mapZero, Memory.perm_unmapNonFrozen]
  simp only [ho, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hp]

theorem execMmap (s : State)
    (hc : s.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED →
      ∀ a, InRegion (s.readReg64 .x0) (pageAlignUp (s.readReg64 .x1).toNat) a →
      s.mem.perm a = some Perm.rw ∨ s.mem.perm a = some Perm.protNone) :
    AppendKeepsWritable s.mem (Arm64.execMmap s).mem := by
  unfold Arm64.execMmap
  dsimp only
  repeat' split
  all_goals first
    | exact refl _
    | exact mapZero _ _ _
    | (apply mapZero_protNone; exact (sanitizeMmapAddr_spec (by assumption)).2.2.2)
    | (apply fixedMap; apply hc; exact beq_iff_eq.mp (by assumption))
    | (apply (unmapNonFrozen _ _ _ (hc (beq_iff_eq.mp (by assumption)))).trans; exact mapZero _ _ _)

theorem execMremap (s : State) :
    AppendKeepsWritable s.mem (Arm64.execMremap s).mem := by
  unfold Arm64.execMremap
  dsimp only
  repeat' split
  all_goals first
    | exact refl _
    | (apply remapRw
       · apply allPerm_canonical (Or.inl rfl)
         simpa only [Bool.not_eq_true, Bool.not_eq_false'] using (by assumption :
           ¬ (!s.mem.allPerm (· == some Perm.rw) (s.readReg64 .x0)
             (pageAlignUp (s.readReg64 .x1).toNat)) = true)
       · exact (sanitizeMmapAddr_spec (by assumption)).2.2.2)

end AppendKeepsWritable

/-- Local validity at the syscall shapes whose physical ownership is proved
by the allocator wrappers. The brk clause allows only query and growth. -/
def AppendWritableSvcValid (svc : State → State) : Prop :=
  ∀ s : State,
    (s.readReg64 .x8 = SYS_BRK →
      (s.readReg64 .x0 = 0#64 ∨ s.brk.toNat ≤ (s.readReg64 .x0).toNat) → svc s = execBrk s) ∧
    (s.readReg64 .x8 = SYS_MUNMAP →
      (∀ a, InRegion (s.readReg64 .x0) (pageAlignUp (s.readReg64 .x1).toNat) a →
        s.mem.perm a = some Perm.rw ∨ s.mem.perm a = some Perm.protNone) → svc s = execMunmap s) ∧
    (s.readReg64 .x8 = SYS_MMAP →
      (s.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED →
        ∀ a, InRegion (s.readReg64 .x0) (pageAlignUp (s.readReg64 .x1).toNat) a →
          s.mem.perm a = some Perm.rw ∨ s.mem.perm a = some Perm.protNone) → svc s = execMmap s) ∧
    (s.readReg64 .x8 = SYS_MPROTECT → s.readReg64 .x2 = MMAP_PROT_RW →
      (∀ a, InRegion (s.readReg64 .x0) (pageAlignUp (s.readReg64 .x1).toNat) a →
        s.mem.perm a = some Perm.rw ∨ s.mem.perm a = some Perm.protNone) → svc s = execMprotect s) ∧
    (s.readReg64 .x8 = MALLOCNG_SYS_MREMAP → MallocngMremapStep s (svc s))

theorem appendWritableSvc_valid : AppendWritableSvcValid appendWritableSvc := by
  intro s
  rcases append_allocSvc_valid s with ⟨hb, hu, hm, hp, hr⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hx hc
    have he := hb hx
    rw [appendWritableSvc_eq (he.symm ▸ AppendKeepsWritable.execBrk s hc)]
    exact he
  · intro hx hc
    have he := hu hx
    rw [appendWritableSvc_eq (he.symm ▸ AppendKeepsWritable.execMunmap s hc)]
    exact he
  · intro hx hc
    have he := hm hx
    rw [appendWritableSvc_eq (he.symm ▸ AppendKeepsWritable.execMmap s hc)]
    exact he
  · intro hx hprot hc
    have he := hp hx hprot
    rw [appendWritableSvc_eq (he.symm ▸ AppendKeepsWritable.execMprotect s hc)]
    exact he
  · intro hx
    have he : allocMallocng s = execMremap s := by
      unfold allocMallocng
      have hx' : s.readReg64 .x8 = SYS_MREMAP := hx
      simp only [hx', SYS_MREMAP, SYS_MPROTECT, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact alloc_mremap s hx' 
    rw [appendWritableSvc_eq (he.symm ▸ AppendKeepsWritable.execMremap s)]
    exact hr hx

end CaseStudies.AlloyRlp.Proofs
