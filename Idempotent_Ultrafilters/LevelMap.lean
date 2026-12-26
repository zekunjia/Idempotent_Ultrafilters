module

public import Idempotent_Ultrafilters.LevelSyntax
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Renaming finite definitions and restricting to earlier indices

Every parameter in a valid name has a strictly lower index. Hence names
with levels in an initial range can be pulled back along the embedding,
and countable initial segments of the index order yield countable
initial segments of valid names.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

variable {I J : Type}

namespace Name

@[simp] theorem map_level (f : I → J) (t : Name I) : (t.map f).level = f t.level := by
  induction t with
  | base => rfl
  | arg _ _ ih _ => exact ih

@[simp] theorem map_form (f : I → J) (t : Name I) : (t.map f).form = t.form := by
  induction t with
  | base => rfl
  | arg _ _ ih _ => exact ih

@[simp] theorem map_params (f : I → J) (t : Name I) :
    (t.map f).params = t.params.map (Name.map f) := by
  induction t with
  | base => rfl
  | arg _ _ ih _ => simp only [map,params,List.map_cons,ih]

@[simp] theorem valid_map [LinearOrder I] [LinearOrder J] (f : I ↪o J) (t : Name I) :
    (t.map f).Valid ↔ t.Valid := by
  induction t with
  | base => rfl
  | arg _ _ ih jh => simp only [map,Valid,ih,jh,map_level,f.lt_iff_lt]

theorem params_lt [LT I] {t : Name I} (ht : t.Valid) {u : Name I} (hu : u ∈ t.params) :
    u.Valid ∧ u.level < t.level := by
  induction t with
  | base => simp [params] at hu
  | arg t v ih _ =>
    rw [params,List.mem_cons] at hu
    rcases hu with rfl|hu
    · exact ht.2
    · exact ih ht.1 hu

theorem range_of_level [LinearOrder I] [LinearOrder J] (f : I ↪o J)
    (initial : ∀ i j, j < f i → j ∈ Set.range f)
    {t : Name J} (ht : t.Valid) (hl : t.level ∈ Set.range f) :
    t ∈ Set.range (Name.map f) := by
  induction t with
  | base j φ =>
    obtain ⟨i,hi⟩ := hl
    exact ⟨base i φ,congrArg (fun x => base x φ) hi⟩
  | arg t u ih jh =>
    have hu : u.level ∈ Set.range f := by
      obtain ⟨i,hi⟩ := hl
      exact initial i _ (hi.symm ▸ ht.2.2)
    obtain ⟨s,rfl⟩ := ih ht.1 hl
    obtain ⟨v,rfl⟩ := jh ht.2.1 hu
    exact ⟨arg s v,rfl⟩

def build (i : I) (φ : Form) : List (Name I) → Name I
  | [] => base i φ
  | u :: l => arg (build i φ l) u

@[simp] theorem build_level (i : I) (φ : Form) (l : List (Name I)) :
    (build i φ l).level = i := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp] theorem build_form (i : I) (φ : Form) (l : List (Name I)) :
    (build i φ l).form = φ := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp] theorem build_params (i : I) (φ : Form) (l : List (Name I)) :
    (build i φ l).params = l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [build,params,ih]

theorem valid_build [LT I] {i : I} {φ : Form} {l : List (Name I)}
    (h : ∀ u ∈ l, u.Valid ∧ u.level < i) : (build i φ l).Valid := by
  induction l with
  | nil => trivial
  | cons u l ih =>
    rw [build,Valid,build_level]
    exact ⟨ih (fun v hv => h v (List.mem_cons_of_mem _ hv)),h u List.mem_cons_self⟩

theorem small_initial [LinearOrder I] (hi : ∀ i : I, (Set.Iio i).Countable) (i : I) :
    {t : Name I | t.Valid ∧ t.level ≤ i}.Countable := by
  have hc : (Set.Iic i).Countable := by
    rw [← Set.Iio_union_right]
    exact (hi i).union (Set.countable_singleton i)
  let _ : Countable (Set.Iic i) := hc.to_subtype
  let f : Set.Iic i ↪o I := OrderEmbedding.subtype (· ∈ Set.Iic i)
  have initial (a : Set.Iic i) (b : I) (e : b < f a) : b ∈ Set.range f :=
    ⟨⟨b,e.le.trans a.property⟩,rfl⟩
  apply (Set.countable_range (Name.map f)).mono
  intro t ht
  exact range_of_level f initial ht.1 ⟨⟨t.level,ht.2⟩,rfl⟩

end Name
end Idempotent_Ultrafilters.Constructible
