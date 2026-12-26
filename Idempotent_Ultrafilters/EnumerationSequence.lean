module

public import Idempotent_Ultrafilters.EnumerationNames

/-!
# Injective presentations of enumeration conditions

Index sets can be any countable well-orders. Order-preserving changes of
index set have no effect on the represented condition. End extension is
exactly inclusion as an initial segment with the same entries.
-/

@[expose] public section

open Set

namespace Idempotent_Ultrafilters.Enumeration

structure Sequence where
  I : Type
  small : Countable I
  lt : I → I → Prop
  wf : WellFounded lt
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  total : ∀ i j, lt i j ∨ i = j ∨ lt j i
  entry : I → Real
  inj : Function.Injective entry

namespace Sequence

variable (s t : Sequence)

def earlier (x y : Real) : Prop :=
  ∃ i j, x = s.entry i ∧ y = s.entry j ∧ s.lt i j

theorem earlier_entries (i j : s.I) :
    s.earlier (s.entry i) (s.entry j) ↔ s.lt i j := by
  refine ⟨?_,fun h => ⟨i,j,rfl,rfl,h⟩⟩
  rintro ⟨k,l,h,e,a⟩
  rwa [s.inj h,s.inj e]

theorem earlier_acc (i : s.I) : Acc s.earlier (s.entry i) := by
  induction i using s.wf.induction with
  | h i ih =>
    apply Acc.intro
    rintro _ ⟨k,j,rfl,h,hk⟩
    exact ih k (by rwa [s.inj h])

def condition : Cond where
  carrier := range s.entry
  before := s.earlier
  small := by
    let _ : Countable s.I := s.small
    exact countable_range _
  dom := by
    rintro _ _ ⟨i,j,rfl,rfl,_⟩
    exact ⟨mem_range_self _,mem_range_self _⟩
  trans := by
    rintro _ _ _ ⟨i,j,rfl,rfl,hij⟩ ⟨k,l,e,rfl,hkl⟩
    exact ⟨i,l,rfl,rfl,s.trans hij (by rwa [s.inj e])⟩
  total := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact (s.total i j).imp ((s.earlier_entries i j).mpr)
      (Or.imp (congrArg s.entry) ((s.earlier_entries j i).mpr))
  acc := by
    rintro _ ⟨i,rfl⟩
    exact s.earlier_acc i

def EndExtends : Prop :=
  ∃ f : t.I → s.I, Function.Injective f ∧
    (∀ i, s.entry (f i) = t.entry i) ∧
    (∀ i j, s.lt (f i) (f j) ↔ t.lt i j) ∧
    ∀ j k, s.lt k (f j) → k ∈ range f

theorem endExtends_iff : s.EndExtends t ↔ s.condition ≤ t.condition := by
  constructor
  · rintro ⟨f,_,hf,he,hs⟩
    constructor
    · rintro _ ⟨i,rfl⟩
      exact ⟨f i,hf i⟩
    · rintro x _ ⟨j,rfl⟩
      change s.earlier x (t.entry j) ↔ t.earlier x (t.entry j)
      constructor
      · rintro ⟨k,l,rfl,e,h⟩
        have eq := s.inj ((hf j).trans e)
        subst l
        obtain ⟨i,rfl⟩ := hs j k h
        rw [hf,t.earlier_entries]
        exact (he i j).mp h
      · rintro ⟨i,l,rfl,e,h⟩
        exact ⟨f i,f j,(hf i).symm,(hf j).symm,(he i j).mpr (by rwa [t.inj e])⟩
  · intro h
    have hmem (i : t.I) : t.entry i ∈ range s.entry := h.1 (mem_range_self i)
    choose f hf using hmem
    refine ⟨f,fun i j e => t.inj (by rw [← hf i,← hf j,e]),hf,?_,?_⟩
    · intro i j
      rw [← s.earlier_entries,hf,hf,← t.earlier_entries]
      exact h.2 _ _ (mem_range_self _)
    · intro j k e
      have a : s.earlier (s.entry k) (t.entry j) := by
        rw [← hf,s.earlier_entries]
        exact e
      obtain ⟨i,_,hi,_,_⟩ := (h.2 _ _ (mem_range_self j)).mp a
      exact ⟨i,s.inj ((hf i).trans hi.symm)⟩

end Sequence

def Cond.sequence (p : Cond) : Sequence where
  I := p.carrier
  small := p.small
  lt i j := p.before i.val j.val
  wf := by
    have hw : WellFounded p.before := by
      constructor
      intro x
      by_cases h : x ∈ p.carrier
      · exact p.acc x h
      · exact Acc.intro x fun _ e => (h (p.dom e).2).elim
    exact InvImage.wf (Subtype.val : p.carrier → Real) hw
  trans := fun h e => p.trans h e
  total i j := (p.total i.property j.property).imp_right (Or.imp_left Subtype.ext)
  entry := Subtype.val
  inj := Subtype.val_injective

@[simp] theorem Cond.sequence_condition (p : Cond) :
    p.sequence.condition = p := by
  apply Cond.ext
  · exact Subtype.range_val
  · funext x y
    apply propext
    constructor
    · rintro ⟨i,j,rfl,rfl,h⟩
      exact h
    · intro h
      exact ⟨⟨x,(p.dom h).1⟩,⟨y,(p.dom h).2⟩,rfl,rfl,h⟩

theorem Sequence.closed (s : ℕ → Sequence)
    (h : ∀ i j, i ≤ j → (s j).EndExtends (s i)) :
    ∃ t : Sequence, ∀ n, t.EndExtends (s n) := by
  obtain ⟨p,hp⟩ := Enumeration.closed (fun i => (s i).condition)
    (fun i j e => ((s j).endExtends_iff (s i)).mp (h i j e))
  refine ⟨p.sequence,fun n => ?_⟩
  rw [Sequence.endExtends_iff,Cond.sequence_condition]
  exact hp n

/-- A covering chain of injective countably indexed well-orders gives a
well-order of all reals with countable proper initial segments. -/
theorem short_of_sequences {ι : Type*} (s : ι → Sequence)
    (chain : ∀ i j, (s i).EndExtends (s j) ∨ (s j).EndExtends (s i))
    (cover : ∀ a, ∃ i, a ∈ range (s i).entry) :
    Bases.Short (fun x y => ∃ i, (s i).earlier x y) := by
  let G := range (fun i => (s i).condition)
  have hg : DirectedOn (· ≥ ·) G := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases chain i j with e | e
    · exact ⟨_,mem_range_self i,le_rfl,((s i).endExtends_iff (s j)).mp e⟩
    · exact ⟨_,mem_range_self j,((s j).endExtends_iff (s i)).mp e,le_rfl⟩
  have hm (a : Real) : Meets G (contains a) := by
    obtain ⟨i,hi⟩ := cover a
    exact ⟨_,mem_range_self i,hi⟩
  have eq : (fun x y => ∃ i, (s i).earlier x y) = order G := by
    funext x y
    apply propext
    constructor
    · rintro ⟨i,h⟩
      exact ⟨_,mem_range_self i,h⟩
    · rintro ⟨_,⟨i,rfl⟩,h⟩
      exact ⟨i,h⟩
  rw [eq]
  exact short hg hm

private theorem le_of_common {p q r : Cond} (hp : r ≤ p) (hq : r ≤ q)
    (e : q.carrier ⊆ p.carrier) : p ≤ q :=
  ⟨e,fun x y hy => (hp.2 x y (e hy)).symm.trans (hq.2 x y hy)⟩

theorem comparable_of_compatible {p q r : Cond} (hp : r ≤ p) (hq : r ≤ q) :
    p ≤ q ∨ q ≤ p := by
  by_cases h : p.carrier ⊆ q.carrier
  · exact Or.inr (le_of_common hq hp h)
  obtain ⟨x,hx,hxq⟩ := not_subset.mp h
  refine Or.inl (le_of_common hp hq ?_)
  intro y hy
  rcases r.total (hp.1 hx) (hq.1 hy) with e | rfl | e
  · exact (hxq (q.dom ((hq.2 _ _ hy).mp e)).1).elim
  · exact hx
  · exact (p.dom ((hp.2 _ _ hx).mp e)).1

theorem filter_is_chain {G} (hg : IsFilter G) {p q} (hp : p ∈ G) (hq : q ∈ G) :
    p ≤ q ∨ q ≤ p := by
  obtain ⟨_,_,hrp,hrq⟩ := hg.directed p hp q hq
  exact comparable_of_compatible hrp hrq

section Converse

variable {R : Bases.OrderRel} (h : Bases.Short R)

private def segment (x : Real) (h : Bases.Short R) : Cond where
  carrier := insert x {y | R y x}
  before a b := R a b ∧ (b = x ∨ R b x)
  small := (h.small x).insert _
  dom := by
    rintro a b ⟨e,k⟩
    exact ⟨Or.inr (k.elim (fun eq => eq ▸ e) (h.trans e)),k⟩
  trans := fun e f => ⟨h.trans e.1 f.1,f.2⟩
  total := fun {a b} ha hb => (h.trich a b).imp (fun e => ⟨e,hb⟩)
    (Or.imp_right fun e => ⟨e,ha⟩)
  acc a ha := by
    clear ha
    induction a using h.wf.induction with
    | h a ih => exact Acc.intro a fun b e => ih b e.1

private theorem segment_le {x y} (e : R x y) : segment y h ≤ segment x h := by
  have inc : (segment x h).carrier ⊆ (segment y h).carrier := by
    rintro z (rfl | hz)
    · exact Or.inr e
    · exact Or.inr (h.trans hz e)
  exact ⟨inc,fun _ _ hy => ⟨fun a => ⟨a.1,hy⟩,fun a => ⟨a.1,inc hy⟩⟩⟩

/-- The precise strength of demanding simultaneous coverage, as distinct
from meeting a given countable subcollection of the dense sets. -/
theorem covering_iff :
    (∃ G, IsFilter G ∧ ∀ a, Meets G (contains a)) ↔ ∃ R, Bases.Short R := by
  constructor
  · rintro ⟨G,hg,hm⟩
    exact ⟨order G,short hg.directed hm⟩
  rintro ⟨S,hs⟩
  let G : Set Cond := {p | ∃ a, segment a hs ≤ p}
  have mem (x : Real) : segment x hs ∈ G := ⟨x,le_rfl⟩
  refine ⟨G,⟨⟨_,mem ∅⟩,?_,?_⟩,fun a => ⟨_,mem a,Or.inl rfl⟩⟩
  · rintro p ⟨a,hp⟩ q ⟨b,hq⟩
    rcases hs.trich a b with e | rfl | e
    · exact ⟨_,mem b,(segment_le hs e).trans hp,hq⟩
    · exact ⟨_,mem a,hp,hq⟩
    · exact ⟨_,mem a,hp,(segment_le hs e).trans hq⟩
  · rintro _ _ ⟨a,ha⟩ he
    exact ⟨a,ha.trans he⟩

end Converse

end Idempotent_Ultrafilters.Enumeration
