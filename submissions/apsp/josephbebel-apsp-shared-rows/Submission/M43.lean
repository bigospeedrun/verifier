module

public meta import Submission.M4
public import Submission.M42
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- The ABI words stored in a descriptor, in increasing address order. -/
def SelectorGeneratorConfig.descriptor {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (base inputBase inputStride : ℕ) : List ℤ :=
  [c.temp,base,inputBase,inputStride,c.depth,c.stack,c.space,c.offset,b,c.coefficient,c.zero,a,c.power,c.records]

@[simp] theorem selectorDescriptor_length {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (base inputBase inputStride : ℕ) : (c.descriptor base inputBase inputStride).length = 14 := rfl

def selectorDescriptorRegisters : List ℤ := [44,42,39,35,34,33,32,31,21,19,18,17,16,5]

private theorem selectorDescriptorPop_frame {w : ℕ} (m : ℤ → BitVec w) (p x : ℤ)
    (regs : List ℤ) (hx : x ≠ 20) (hn : x ∉ regs) :
    selectorPopWordsState m p regs x = m x := by
  induction regs generalizing m p with
  | nil => rfl
  | cons r rs ih =>
    have h : x ≠ r ∧ x ∉ rs := by simpa using hn
    rw [selectorPopWordsState,ih _ _ h.2,Function.update_of_ne h.1,Function.update_of_ne hx]

private theorem selectorDescriptorPop_data {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (regs : List ℤ) (j : Fin regs.length) (hn : regs.Nodup)
    (hreg : ∀ r ∈ regs, r < 46 ∧ r ≠ 20) (hp : 46+(regs.length:ℤ) ≤ p) :
    selectorPopWordsState m p regs (regs.get j) = m (p-1-j.val) := by
  induction regs generalizing m p with
  | nil => exact j.elim0
  | cons r rs ih =>
    have hn' := List.nodup_cons.mp hn
    have hreg' (x : ℤ) (hx : x ∈ rs) := hreg x (List.mem_cons_of_mem _ hx)
    have hr := (hreg _ List.mem_cons_self).1
    have hlen : ((r::rs).length:ℤ) = (rs.length:ℤ)+1 := by simp
    let mid := Function.update (Function.update m 20 (BitVec.ofInt w (p-1))) r (m (p-1))
    refine Fin.cases ?_ (fun j => ?_) j
    · change selectorPopWordsState mid (p-1) rs r = m (p-1-0)
      rw [selectorDescriptorPop_frame mid _ r rs (hreg _ List.mem_cons_self).2 hn'.1,sub_zero]
      exact Function.update_self ..
    · rw [hlen] at hp
      change selectorPopWordsState mid (p-1) rs (rs.get j) = m _
      rw [ih mid (p-1) j hn'.2 hreg' (by omega)]
      have hj : (j.val:ℤ) < rs.length := by exact_mod_cast j.isLt
      have hv : mid (p-1-1-↑j.val) = m (p-1-1-↑j.val) := by
        simp only [mid,Function.update_of_ne (by omega : p-1-1-↑j.val ≠ r),
          Function.update_of_ne (by omega : p-1-1-↑j.val ≠ 20)]
      rw [hv]
      congr 1
      change p-1-1-(j.val:ℤ) = p-1-((j.val+1:ℕ):ℤ)
      push_cast
      omega

def selectorLoadDescriptor : List EndStatement.Instr :=
  .one 1 :: selectorStackPopWords selectorDescriptorRegisters

theorem selectorLoadDescriptor_length : selectorLoadDescriptor.length = 29 := by
  simp [selectorLoadDescriptor,selectorDescriptorRegisters]

/-- Load an immutable descriptor through its past-the-end pointer in cell
20. The fixed loader executes 29 instructions, then the transform can
reuse that cell for its own stack cursor. -/
theorem selectorLoadDescriptor_continue {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (p : ℤ) (base inputBase inputStride t : ℕ)
    (hp : 46 ≤ p) (hend : p+14 < (2:ℤ)^(w-1)) (hptr : m 20 = BitVec.ofInt w (p+14))
    (hdesc : ∀ i : Fin 14, m (p+i.val) = BitVec.ofInt w (c.descriptor base inputBase inputStride)[i.val]) :
    let P := before ++ selectorLoadDescriptor ++ after
    ∃ next, EndStatement.exec P (t+29) before.length m = EndStatement.exec P t (before.length+29) next ∧
      SelectorInitArguments c next base inputBase inputStride ∧
      next 20 = BitVec.ofInt w p ∧
      ∀ x : ℤ, x ≠ 1 → x ≠ 20 → x ∉ selectorDescriptorRegisters → next x = m x := by
  let e := before.length
  let P := before ++ selectorLoadDescriptor ++ after
  let regs := selectorDescriptorRegisters
  let mid := Function.update m 1 (1:BitVec w)
  let pre := before ++ [EndStatement.Instr.one 1]
  let next := selectorPopWordsState mid (p+14) regs
  have hpre : pre.length = e+1 := by simp [pre,e]
  have hFirst : EndStatement.exec P (t+29) e m = EndStatement.exec P (t+28) pre.length mid := by
    have hat : P.getD e .reject = .one 1 := by
      simp [P,e,selectorLoadDescriptor,List.append_assoc,List.getD]
    rw [show t+29 = (t+28)+1 by omega,EndStatement.exec,hat,hpre]
    change EndStatement.exec P (t+28) (e+1) (fun x => if x=(1:ℤ) then 1 else m x) = _
    congr 1
    funext x
    rw [show mid x = _ from Function.update_apply ..]
  have hregs (r : ℤ) (hr : r ∈ regs) : r < 46 ∧ r ≠ 20 ∧ r ≠ 1 := by
    simp [regs,selectorDescriptorRegisters] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  have hlen : regs.length = 14 := rfl
  have hnodup : regs.Nodup := by decide
  obtain ⟨he,hptr',hframe⟩ := selectorStackPopWords_continue pre after mid regs (p+14) t
    (by have h := c.wordWidth; omega) (by rw [hlen]; omega) hend
    ((Function.update_of_ne (by decide : (20:ℤ) ≠ 1) _ _).trans hptr) (Function.update_self ..)
    (fun r hr => (hregs r hr).2)
  have hSecond : EndStatement.exec P (t+28) pre.length mid = EndStatement.exec P t (e+29) next := by
    have hcode : pre ++ selectorStackPopWords regs ++ after = P := by
      simp [P,pre,regs,selectorLoadDescriptor,List.append_assoc]
    rw [hcode] at he
    simpa only [hlen,hpre,Nat.add_assoc,next] using he
  have hSlot (j : Fin regs.length) : next (regs.get j) =
      BitVec.ofInt w (c.descriptor base inputBase inputStride)[13-j.val] := by
    have hj : j.val < 14 := by exact j.isLt
    let i : Fin 14 := ⟨13-j.val,by omega⟩
    have he : p+14-1-(j.val:ℤ) = p+i.val := by
      have he' : (i.val:ℤ) = 13-j.val := Int.ofNat_sub (by omega)
      rw [he']
      omega
    have hx : p+(i.val:ℤ) ≠ 1 := by omega
    have hd := selectorDescriptorPop_data mid (p+14) regs j hnodup
      (fun r hr => ⟨(hregs r hr).1,(hregs r hr).2.1⟩) (by rw [hlen]; omega)
    rw [he,show mid (p+i.val) = m (p+i.val) from Function.update_of_ne hx _ _] at hd
    exact hd.trans (hdesc i)
  refine ⟨next,hFirst.trans hSecond,?_,?_,?_⟩
  · exact ⟨hSlot ⟨13,by rw [hlen]; decide⟩,hSlot ⟨12,by rw [hlen]; decide⟩,hSlot ⟨11,by rw [hlen]; decide⟩,hSlot ⟨10,by rw [hlen]; decide⟩,hSlot ⟨9,by rw [hlen]; decide⟩,hSlot ⟨8,by rw [hlen]; decide⟩,hSlot ⟨7,by rw [hlen]; decide⟩,hSlot ⟨6,by rw [hlen]; decide⟩,hSlot ⟨5,by rw [hlen]; decide⟩,
      hSlot ⟨4,by rw [hlen]; decide⟩,hSlot ⟨3,by rw [hlen]; decide⟩,hSlot ⟨2,by rw [hlen]; decide⟩,hSlot ⟨1,by rw [hlen]; decide⟩,hSlot ⟨0,by rw [hlen]; decide⟩⟩
  · simpa [hlen,next] using hptr'
  · intro x hx h20 hxr
    exact (hframe x h20 hxr).trans (Function.update_of_ne hx _ _)

/-- Descriptor words in increasing address order are the ID cursor, value
cursor, accumulator base, negative count, jump flag, and one. -/
def selectorScatterLoadRegisters : List ℤ := [19,15,14,12,11,10]

def selectorScatterLoadDescriptor : List EndStatement.Instr :=
  selectorStackPopWords selectorScatterLoadRegisters


end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- One tile's static metadata is 51 consecutive words. Each transform
descriptor is preceded by its own past-the-end pointer. -/
structure SelectorTileMetadataLayout where
  start : ℕ

namespace SelectorTileMetadataLayout

def leftPointer (p : SelectorTileMetadataLayout) : ℕ := p.start
def rightPointer (p : SelectorTileMetadataLayout) : ℕ := p.start+15
def products (p : SelectorTileMetadataLayout) : ℕ := p.start+30
def outputPointer (p : SelectorTileMetadataLayout) : ℕ := p.start+36
def limit (p : SelectorTileMetadataLayout) : ℕ := p.start+51





end SelectorTileMetadataLayout

def SelectorGeneratorConfig.descriptorWithPointer {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (p : ℤ) (base inputBase stride : ℕ) : List ℤ :=
  (p+15)::c.descriptor base inputBase stride

@[simp] theorem selectorDescriptorWithPointer_length {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (p : ℤ) (base inputBase stride : ℕ) :
    (c.descriptorWithPointer p base inputBase stride).length = 15 := rfl

def selectorProductDescriptorWords (left right output len : ℕ) : List ℤ :=
  [left,right,output,-(len:ℤ),1,-1]

@[simp] theorem selectorProductDescriptorWords_length (left right output len : ℕ) :
    (selectorProductDescriptorWords left right output len).length = 6 := rfl

/-- Data contract for a contiguous metadata fragment. -/
def SelectorMetadataLoaded {w : ℕ} (m : ℤ → BitVec w) (p : ℤ) (values : List ℤ) : Prop :=
  ∀ i : Fin values.length, m (p+i.val) = BitVec.ofInt w (values.get i)

theorem selectorMetadataLoaded_split {w : ℕ} (m : ℤ → BitVec w)
    (p : ℤ) (left right : List ℤ) (h : SelectorMetadataLoaded m p (left++right)) :
    SelectorMetadataLoaded m p left ∧ SelectorMetadataLoaded m (p+left.length) right := by
  constructor
  · intro i
    have hi : i.val < (left++right).length := by simp; omega
    have hget : (left++right)[i.val] = left[i.val] := List.getElem_append_left i.isLt
    exact (h ⟨i.val,hi⟩).trans (congrArg (BitVec.ofInt w) hget)
  · intro i
    have hi : left.length+i.val < (left++right).length := by simp
    have hget : (left++right)[left.length+i.val] = right[i.val] := by
      rw [List.getElem_append_right (by omega : left.length ≤ left.length+i.val)]
      simp
    have h' := (h ⟨left.length+i.val,hi⟩).trans (congrArg (BitVec.ofInt w) hget)
    change m (p+((left.length+i.val:ℕ):ℤ)) = _ at h'
    simpa [Nat.cast_add,add_assoc] using h'














end APSPResearch

end
end
