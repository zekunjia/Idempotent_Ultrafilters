module

public import Idempotent_Ultrafilters.LevelValue
public import Idempotent_Ultrafilters.LevelFormula
public import Idempotent_Ultrafilters.UniverseReals

/-! # The hierarchy of first-order definable subsets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Universe (V)

variable {I : Type} [LinearOrder I] [WellFoundedLT I]

open ForcingName

def definables (D : Set V) : Set V :=
  {z | ∃ (n : ℕ) (φ : Formula (n+1)) (a : Fin n → V), (∀ k, a k ∈ D) ∧
    ∀ x, x ∈ z ↔ x ∈ D ∧ φ.sat D (Fin.cons x a)}

theorem level_def (i : I) (z : V) :
    z ∈ definables (earlier i) ↔ ∃ t : Name I, t.Valid ∧ t.level = i ∧ value t = z := by
  constructor
  · rintro ⟨n, φ, a, ha, h⟩
    change ∀ k, ∃ s : Name I, s.Valid ∧ s.level < i ∧ value s = a k at ha
    choose s hs hl he using ha
    have hv : (Name.build i (Form.ofFormula φ) (List.ofFn s)).Valid := by
      apply Name.valid_build
      simp only [List.mem_ofFn]
      rintro _ ⟨k, rfl⟩
      exact ⟨hs k, hl k⟩
    refine ⟨_, hv, Name.build_level .., ZFSet.ext fun x => ?_⟩
    rw [mem_value hv, h, Name.build_level, Name.build_form, Name.build_params,
      List.map_ofFn, show value ∘ s = a from funext he, ← Form.cons_assignment,
      Form.holds_ofFormula]
  · rintro ⟨t, ht, rfl, rfl⟩
    let a := t.params.map value
    refine ⟨a.length, t.form.toFormula (a.length+1), a.get, ?_, fun x => ?_⟩
    · intro k
      have hk : a.get k ∈ t.params.map value := List.get_mem ..
      obtain ⟨u, hu, he⟩ := List.mem_map.mp hk
      exact ⟨u, (Name.params_lt ht hu).1, (Name.params_lt ht hu).2, he⟩
    · rw [mem_value ht, Form.sat_toFormula, Form.cons_assignment, List.ofFn_get]

theorem earlier_eq (i : I) :
    earlier i = ⋃ j < i, definables (earlier j) := by
  ext z
  simp only [Set.mem_iUnion, level_def]
  constructor
  · rintro ⟨t, ht, hl, he⟩
    exact ⟨t.level, hl, t, ht, rfl, he⟩
  · rintro ⟨j, hj, t, ht, rfl, he⟩
    exact ⟨t, ht, hj, he⟩

theorem domain_eq (J : Type) [LinearOrder J] [WellFoundedLT J] :
    domain J = ⋃ j : J, definables (earlier j) := by
  ext z
  simp only [Set.mem_iUnion, level_def]
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨t.level, t, ht, rfl, he⟩
  · rintro ⟨j, t, ht, _, he⟩
    exact ⟨t, ht, he⟩

/-- Membership at some set-sized stage; the index order need not be countable. -/
def InL (z : V) : Prop :=
  ∃ (J : Type) (_ : LinearOrder J) (_ : WellFoundedLT J), z ∈ domain J

def RealsInL : Prop := ∀ X : Set ℕ, InL (Universe.real X)

def VEqualsL : Prop := ∀ z : V, InL z

theorem VEqualsL.reals (h : VEqualsL) : RealsInL :=
  fun X => h (Universe.real X)

theorem hierarchy_unique (d : I → Set V)
    (hd : ∀ i, d i = ⋃ j < i, definables (d j)) : d = earlier := by
  funext i
  induction i using (wellFounded_lt (α := I)).induction with
  | h i ih =>
    rw [hd, earlier_eq]
    exact Set.iUnion_congr fun j => Set.iUnion_congr fun hj => by rw [ih j hj]

end Idempotent_Ultrafilters.Constructible
