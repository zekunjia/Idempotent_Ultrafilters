module

public import Idempotent_Ultrafilters.UniverseLogic
public import Idempotent_Ultrafilters.LevelMap
public import Idempotent_Ultrafilters.LevelSemantics

/-! # Evaluation of finite definitions along a well-order -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Universe (V)

variable {I : Type} [LinearOrder I] [WellFoundedLT I]

noncomputable def evaluate (i : I)
    (rec : ∀ j : I, j < i → Name I → V) (t : Name I) : V :=
  let w := fun s : Name I => if h : s.level < i then rec s.level h s else (∅ : V)
  let D := ZFSet.range (fun s : {s : Name I // s.Valid ∧ s.level < i} => w s.val)
  ZFSet.sep (fun z => t.form.Holds {x | x ∈ D} Eq (· ∈ ·) (z :: t.params.map w)) D

noncomputable def value (t : Name I) : V :=
  (wellFounded_lt (α := I)).fix (C := fun _ => Name I → V) evaluate t.level t

def earlier (i : I) : Set V :=
  {z | ∃ t : Name I, t.Valid ∧ t.level < i ∧ value t = z}

def domain (J : Type) [LinearOrder J] [WellFoundedLT J] : Set V :=
  {z | ∃ t : Name J, t.Valid ∧ value t = z}

theorem mem_value {t : Name I} (ht : t.Valid) (z : V) :
    z ∈ value t ↔ z ∈ earlier t.level ∧
      t.form.Holds (earlier t.level) Eq (· ∈ ·) (z :: t.params.map value) := by
  let w := fun s : Name I => if s.level < t.level then value s else (∅ : V)
  let D := ZFSet.range (fun s : {s : Name I // s.Valid ∧ s.level < t.level} => w s.val)
  have hw (s : Name I) (hs : s.level < t.level) : w s = value s := by simp [w, hs]
  have hd : {x | x ∈ D} = earlier t.level := by
    ext x
    change x ∈ D ↔ _
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨⟨s, hv, hl⟩, rfl⟩
      exact ⟨s, hv, hl, (hw s hl).symm⟩
    · rintro ⟨s, hv, hl, rfl⟩
      exact ⟨⟨s, hv, hl⟩, hw s hl⟩
  have hp : t.params.map w = t.params.map value :=
    List.map_congr_left fun s hs => hw s (Name.params_lt ht hs).2
  conv_lhs => rw [value, WellFounded.fix_eq]
  rw [evaluate, ZFSet.mem_sep]
  change z ∈ {x | x ∈ D} ∧
    t.form.Holds {x | x ∈ D} Eq (· ∈ ·) (z :: t.params.map w) ↔ _
  rw [hd, hp]

theorem domain_trans (x : V) (hx : x ∈ domain I) (y : V) (hy : y ∈ x) : y ∈ domain I := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨u, hu, _, h⟩ := ((mem_value ht y).mp hy).1
  exact ⟨u, hu, h⟩

end Idempotent_Ultrafilters.Constructible
