module

public import Idempotent_Ultrafilters.LevelCover
public import Idempotent_Ultrafilters.LevelValue

/-!
# The part of the hierarchy supported by a subset of indices

A name on a suborder is first included into the full order and only
then evaluated. This is different from evaluating it in the suborder.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Universe (V)

variable {I : Type} [LinearOrder I] [WellFoundedLT I]

def small (C : Set I) : Set V :=
  {z | ∃ t : Name C, t.Valid ∧ value (t.map Subtype.val) = z}

theorem small_iff {C : Set I} {x : V} :
    x ∈ small C ↔ ∃ t : Name I, t.Valid ∧ t.support ⊆ C ∧ value t = x := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,(t.valid_subtype).mpr ht,Name.range_subtype.mp ⟨t,rfl⟩,rfl⟩
  · rintro ⟨t,ht,st,rfl⟩
    obtain ⟨u,rfl⟩ := Name.range_subtype.mpr st
    exact ⟨u,(u.valid_subtype).mp ht,rfl⟩

theorem small_mono : Monotone (small (I := I)) := by
  intro C D sub x hx
  obtain ⟨t,ht,st,rfl⟩ := small_iff.mp hx
  exact small_iff.mpr ⟨t,ht,st.trans sub,rfl⟩

theorem small_domain (C : Set I) : small C ⊆ domain I := by
  intro x hx
  obtain ⟨t,ht,_,rfl⟩ := small_iff.mp hx
  exact ⟨t,ht,rfl⟩

theorem small_countable {C : Set I} (hc : C.Countable) : (small C).Countable := by
  let _ : Countable C := hc.to_subtype
  apply (Set.countable_range (fun t : Name C => value (t.map Subtype.val))).mono
  rintro x ⟨t,_,rfl⟩
  exact ⟨t,rfl⟩

theorem stage_of_small {s : ℕ → Set I} (hs : Monotone s) {x : V}
    (hx : x ∈ small (⋃ i, s i)) : ∃ i, x ∈ small (s i) := by
  obtain ⟨t,ht,st,rfl⟩ := small_iff.mp hx
  obtain ⟨i,hi⟩ := stage_of_finite hs t.support_finite st
  exact ⟨i,small_iff.mpr ⟨t,ht,hi,rfl⟩⟩

theorem small_cover (I : Type) [LinearOrder I] [WellFoundedLT I] {A : Set V}
    (ha : A.Countable) (sub : A ⊆ domain I) :
    ∃ C : Set I, C.Countable ∧ A ⊆ small C := by
  let _ : Countable A := ha.to_subtype
  obtain ⟨C,hc,he⟩ := cover_supports (fun a : A => fun t : Name I => t.Valid ∧ value t = a.val)
  refine ⟨C,hc,fun x hx => ?_⟩
  obtain ⟨t,st,ht,eq⟩ := he ⟨x,hx⟩ (sub hx)
  exact small_iff.mpr ⟨t,ht,st,eq⟩

/-- Closure under extensionality witnesses, earlier-level representatives
and existential witnesses over earlier levels. -/
structure Closed (C : Set I) : Prop where
  separates : ∀ x ∈ small C, ∀ y ∈ small C, x ≠ y → ∃ z ∈ small C, ¬(z ∈ x ↔ z ∈ y)
  reflects : ∀ i : C, ∀ x ∈ small C, x ∈ earlier i.val →
    ∃ t : Name C, t.Valid ∧ t.level < i ∧ value (t.map Subtype.val) = x
  witnesses : ∀ (i : C) (φ : Form) (l : List V), (∀ x ∈ l, x ∈ small C) →
    (∃ y ∈ earlier i.val, φ.Holds (earlier i.val) Eq (· ∈ ·) (y::l)) →
      ∃ y ∈ small C, y ∈ earlier i.val ∧ φ.Holds (earlier i.val) Eq (· ∈ ·) (y::l)

end Idempotent_Ultrafilters.Constructible
