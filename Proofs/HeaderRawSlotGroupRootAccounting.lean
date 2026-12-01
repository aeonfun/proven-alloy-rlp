module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootFull

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Actual metadata, count selection and root mmap compose their exact
physical/RW accounting. The bound never includes unrelated initial memory. -/
theorem raw_slot_group_root_growth [RlpRawPlaced]
    {entry sm sr count root sf : State} {st st' : MallocngSt} {m mb : BitVec 64}
    {sc peakCount len : Nat}
    (h : RawSlotGroupCountHistory entry sm sr count st st' m sc peakCount)
    (hp : RawSlotPureStatePres count root) (hm : RawSlotRootMapping root sf mb len) :
    physPlusRw entry ≤ physPlusRw sf ∧
    rwBytes sf.mem ≤ rwBytes entry.mem + 4096 + allocMetaPlacedByteBound peakCount + len ∧
    entry.physMemAvail ≤ sf.physMemAvail + 4096 + allocMetaPlacedByteBound peakCount + len := by
  obtain ⟨hUse, cnt, hc⟩ := h.count
  have hcp := hc.2.2.2.2.2.2.2.2.2.1
  have hperm : root.mem.perm = sr.mem.perm := hp.2.2.trans hcp.2.2
  have hphys : root.physMemAvail = sr.physMemAvail := hp.2.1.trans hcp.2.1
  have hroot : physPlusRw root = physPlusRw sr := by
    simp only [physPlusRw, hphys, rwBytes_congr (fun a => congrFun hperm a)]
  have hpre : physPlusRw sm = physPlusRw entry := by
    simp only [physPlusRw, h.entryCall.2.2.1, h.entryCall.2.1.2.1]
  have hcharge := raw_slot_root_mapping_charge hm
  have hmapPot : physPlusRw sf = physPlusRw root := by unfold physPlusRw; omega
  have hpot : physPlusRw entry ≤ physPlusRw sf := by
    rw [hmapPot, hroot, ← hpre]; exact h.metadata.2.2.2.1
  have hrwRoot : rwBytes root.mem = rwBytes sr.mem := rwBytes_congr (fun a => congrFun hperm a)
  exact ⟨hpot, by have := h.rwGrowth; omega, by have := h.physicalCharge; omega⟩

/-- Any earlier decoder RW cover survives actual metadata allocation,
count/dispatch, fresh root mmap and absorption into the exact next core. -/
theorem raw_slot_group_root_cover [RlpRawPlaced]
    {initial entry sm sr count root sf : State} {st st' : MallocngSt} {m mb : BitVec 64}
    {sc peakCount len lastIdx : Nat} {actB seq : BitVec 8} {unmap bounces : List (BitVec 8)}
    {tail : List (BitVec 64)} (hscU : sc < st'.ctx.usageByClass.length)
    (h : RawSlotGroupCountHistory entry sm sr count st st' m sc peakCount)
    (hp : RawSlotPureStatePres count root) (hm : RawSlotRootMapping root sf mb len)
    (hpos : 0 < len / 4096) (hdiv : len / 4096 * 4096 = len)
    (hc : HeapRwCover initial.mem entry.mem (dynamicRootRegions st)) :
    HeapRwCover initial.mem sf.mem (dynamicRootRegions
      (rawSlotRootState st' m mb sc lastIdx (len / 4096) actB
        (st'.ctx.mmapCounter + 1#32) unmap bounces seq tail hscU)) := by
  have hcm : HeapRwCover initial.mem sm.mem (dynamicRootRegions st) := by
    simpa only [h.entryCall.2.2.1] using hc
  have hcr := raw_meta_history_cover hcm h.upgrade h.noOrphan
  obtain ⟨_, cnt, hcnt⟩ := h.count
  have hcp := hcnt.2.2.2.2.2.2.2.2.2.1
  have hperm : root.mem.perm = sr.mem.perm := hp.2.2.trans hcp.2.2
  have hcroot : HeapRwCover initial.mem root.mem (dynamicRootRegions st') := by
    simpa only [HeapRwCover, hperm] using hcr
  have hcf := raw_slot_root_mapping_cover hcroot hm
  intro a ha
  rcases hcf a ha with hold | ⟨r, hr, hin⟩
  · exact Or.inl hold
  · exact Or.inr ⟨r, raw_slot_root_roots st' m mb sc lastIdx (len / 4096) actB
      (st'.ctx.mmapCounter + 1#32) unmap bounces seq tail hscU hpos r
      (by simpa only [hdiv] using hr), hin⟩

/-- If the root mmap actually terminates for shortage, all metadata
physical effects and its one-page promotion witness remain exact at that
terminal state. This is internal execution accounting, not a new outcome. -/
theorem raw_slot_group_root_oom_accounting [RlpRawPlaced]
    {entry sm sr count root sf : State} {st st' : MallocngSt} {m : BitVec 64}
    {sc peakCount len : Nat}
    (h : RawSlotGroupCountHistory entry sm sr count st st' m sc peakCount)
    (hp : RawSlotPureStatePres count root) (ho : RawSlotRootMapOom root sf len) :
    physPlusRw entry ≤ physPlusRw sf ∧ RawMetaUpgrade st entry sf ∧
    rwBytes sf.mem ≤ rwBytes entry.mem + 4096 + allocMetaPlacedByteBound peakCount ∧
    entry.physMemAvail ≤ sf.physMemAvail + 4096 + allocMetaPlacedByteBound peakCount ∧
    MallocngNoGapOrPhys sf len := by
  obtain ⟨_, cnt, hc⟩ := h.count
  have hcp := hc.2.2.2.2.2.2.2.2.2.1
  have hperm : sf.mem.perm = sr.mem.perm := ho.2.1.trans (hp.2.2.trans hcp.2.2)
  have hphys : sf.physMemAvail = sr.physMemAvail := ho.2.2.1.trans (hp.2.1.trans hcp.2.1)
  have hrw : rwBytes sf.mem = rwBytes sr.mem := rwBytes_congr (fun a => congrFun hperm a)
  have hpre : physPlusRw sm = physPlusRw entry := by
    simp only [physPlusRw, h.entryCall.2.2.1, h.entryCall.2.1.2.1]
  have hf : physPlusRw sf = physPlusRw sr := by simp only [physPlusRw, hphys, hrw]
  have hpot : physPlusRw entry ≤ physPlusRw sf := by
    rw [hf, ← hpre]; exact h.metadata.2.2.2.1
  have hup : RawMetaUpgrade st entry sf := by
    simpa only [RawMetaUpgrade, HeapRwUpgrade, hperm, h.entryCall.2.2.1] using h.upgrade
  exact ⟨hpot, hup, by rw [hrw]; exact h.rwGrowth,
    by rw [hphys]; exact h.physicalCharge, ho.2.2.2⟩

end CaseStudies.AlloyRlp.Proofs.Raw
