module

public import Idempotent_Ultrafilters.MixedDomainIndex

/-! # Equality and membership in the combined domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.MixedDomain

open Mixed Set

variable {n r k : ℕ} {S W : Family}

variable {e : ℕ → V} {x y : Tuple n r → V}
namespace Index

theorem isFamily (a : Index S W e) (hx : Value S e x) :
    Rel S W fun v => x v = family W := by
  cases hx with
  | indexed hi =>
    obtain ⟨k,hk⟩ := a.predicate
    exact (same hi (numeral k)).congr fun v _ => by rw [← hk,a.injective.eq_iff]
  | @subset X h =>
    apply (same (n := n) (r := r) (numeral 0) (numeral 0)).neg.congr
    intro v _
    exact iff_of_false (not_not_intro rfl) (Ne.symm (a.distinct _))

theorem below (a : Index S W e) (hx : Value S e x) (v : Tuple n r)
    (ne : x v ≠ family W) : ∀ z ∈ x v, z ∈ range e := by
  cases hx with
  | indexed => exact a.closed _ ne
  | subset =>
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_real_iff.mp hz
    exact a.numbers i

theorem equal (a : Index S W e) (hx : Value S e x) (hy : Value S e y) :
    Rel S W fun v => x v = y v := by
  have all : Rel S W fun v => ∀ i, e i ∈ x v ↔ e i ∈ y v := by
    apply Rel.allNum
    exact (a.member (.var 0) hx.number).iff (a.member (.var 0) hy.number)
  apply (((a.isFamily hx).iff (a.isFamily hy)).and all).congr
  intro v _
  constructor
  · rintro ⟨p,q⟩
    by_cases t : x v = family W
    · exact t.trans (p.mp t).symm
    have s := a.below hx v t
    have u := a.below hy v (mt p.mpr t)
    ext z
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := s _ h
      exact (q i).mp h
    · intro h
      obtain ⟨i,rfl⟩ := u _ h
      exact (q i).mpr h
  · intro t
    rw [t]
    exact ⟨Iff.rfl,fun _ => Iff.rfl⟩

theorem mem (a : Index S W e) (hx : Value S e x) (hy : Value S e y) :
    Rel S W fun v => x v ∈ y v := by
  cases hx with
  | indexed hi => exact a.member hi hy
  | @subset X h =>
    have r : Rel S W fun v => ∃ i, e i = real (X v) ∧ e i ∈ y v := by
      apply Rel.exNum
      exact (a.equal (.indexed (.var 0)) (.subset h.number)).and (a.member (.var 0) hy.number)
    apply (r.or ((a.isFamily hy).and h.query)).congr
    intro v _
    constructor
    · rintro (⟨i,t,p⟩|⟨p,t⟩)
      · rwa [t] at p
      · rw [p]
        exact mem_family.mpr t
    · intro p
      by_cases d : y v = family W
      · rw [d] at p
        exact Or.inr ⟨d,mem_family.mp p⟩
      obtain ⟨i,t⟩ := a.below hy v d _ p
      exact Or.inl ⟨i,t,t.symm ▸ p⟩

end Index

end Idempotent_Ultrafilters.Universe.MixedDomain
