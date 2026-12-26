module

public import Idempotent_Ultrafilters.LevelClosure
public import Idempotent_Ultrafilters.LevelElementary
public import Idempotent_Ultrafilters.LevelHierarchy
public import Idempotent_Ultrafilters.LevelShort

/-!
# Condensation for closed supports

On a support closed under witnesses and earlier presentations, evaluation
in the induced order agrees with transitive collapse of the supported part
of the original hierarchy. Applying this to countable supports containing
a real and the natural numbers present in the hierarchy gives countable
presentations of constructible reals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Universe

variable {I : Type} [LinearOrder I] [WellFoundedLT I] {C : Set I}

theorem Closed.witnessClosed (hc : Closed C) (i : C) :
    WitnessClosed (small C) (earlier i.val) := by
  intro φ a ha he
  obtain ⟨y,hy,dy,ev⟩ := hc.witnesses i φ a ha he
  exact ⟨y,⟨hy,dy⟩,ev⟩

private theorem condense_step (hc : Closed C) (i : C)
    (ih : ∀ t : Name C, t.level < i → t.Valid →
      value t = collapse (small C) (value (t.map Subtype.val))) :
    earlier i = collapse (small C) '' (small C ∩ earlier i.val) := by
  ext z
  constructor
  · rintro ⟨t,ht,lt,rfl⟩
    refine ⟨_,⟨⟨t,ht,rfl⟩,⟨_,t.valid_subtype.mpr ht,?_,rfl⟩⟩,(ih t lt ht).symm⟩
    rw [Name.map_level]
    exact lt
  · rintro ⟨x,⟨hx,dx⟩,rfl⟩
    obtain ⟨t,ht,lt,rfl⟩ := hc.reflects i x hx dx
    exact ⟨t,ht,lt,ih t lt ht⟩

theorem Closed.condense (hc : Closed C) {t : Name C} (ht : t.Valid) :
    value t = collapse (small C) (value (t.map Subtype.val)) := by
  induction t using (Name.before_wf (I := C)).induction with
  | h t ih =>
    have step (u : Name C) (hl : u.level < t.level) := ih u (Or.inl hl)
    have ee := condense_step hc t.level step
    let l := (t.map Subtype.val).params.map value
    have ep : l.map (collapse (small C)) = t.params.map value := by
      dsimp only [l]
      rw [Name.map_params,List.map_map,List.map_map]
      apply List.map_congr_left
      intro u hu
      exact (step u (Name.params_lt ht hu).2 (Name.params_lt ht hu).1).symm
    have par : ∀ x ∈ l, x ∈ small C := by
      dsimp only [l]
      rw [Name.map_params,List.map_map]
      intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      exact ⟨u,(Name.params_lt ht hu).1,rfl⟩
    have at_point (y : V) (hy : y ∈ small C) :
        t.form.Holds (earlier t.level.val) Eq (· ∈ ·) (y :: l) ↔
          t.form.Holds (earlier t.level) Eq (· ∈ ·)
            (collapse (small C) y :: t.params.map value) := by
      have hall : ∀ x ∈ y :: l, x ∈ small C := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | e
        · exact hy
        · exact par x e
      have eq := Form.holds_collapse (hc.witnessClosed t.level) hc.separates t.form _ hall
      rw [List.map_cons,ep,← ee] at eq
      exact eq
    apply ZFSet.ext
    intro z
    rw [mem_value ht,mem_collapse]
    constructor
    · rintro ⟨hz,φ⟩
      obtain ⟨y,⟨hy,dy⟩,rfl⟩ := ee ▸ hz
      refine ⟨y,hy,?_,rfl⟩
      rw [mem_value (t.valid_subtype.mpr ht),Name.map_level,Name.map_form]
      exact ⟨dy,(at_point y hy).mpr φ⟩
    · rintro ⟨y,hy,dy,rfl⟩
      rw [mem_value (t.valid_subtype.mpr ht),Name.map_level,Name.map_form] at dy
      exact ⟨ee.symm ▸ Set.mem_image_of_mem _ ⟨hy,dy.1⟩,(at_point y hy).mp dy.2⟩

theorem Closed.earlier_eq (hc : Closed C) (i : C) :
    earlier i = collapse (small C) '' (small C ∩ earlier i.val) :=
  condense_step hc i fun _ _ ht => hc.condense ht

theorem Closed.domain_eq (hc : Closed C) :
    domain C = collapse (small C) '' small C := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,⟨t,ht,rfl⟩,(hc.condense ht).symm⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,hc.condense ht⟩

theorem countable_level {X : Set ℕ} (h : InL (real X)) :
    ∃ (J : Type) (_ : LinearOrder J) (_ : WellFoundedLT J) (_ : Countable J),
      real X ∈ domain J := by
  obtain ⟨J,o,w,hx⟩ := h
  let A := domain J ∩ insert (real X) (Set.range nat)
  have ha : A.Countable := ((Set.countable_range nat).insert _).mono Set.inter_subset_right
  obtain ⟨D,hd,hs,hc⟩ := exists_closed J ha Set.inter_subset_left
  have hs' (n : ℕ) (hn : nat n ∈ domain J) : nat n ∈ small D := hs ⟨hn,Or.inr ⟨n,rfl⟩⟩
  refine ⟨D,inferInstance,inferInstance,hd.to_subtype,?_⟩
  rw [hc.domain_eq]
  exact ⟨_,hs ⟨hx,Or.inl rfl⟩,collapse_real_of_domain (domain J) domain_trans hs' X hx⟩

theorem RealsInL.short (h : RealsInL) : Bases.Short Rel :=
  rel_short fun X => countable_level (h X)

end Idempotent_Ultrafilters.Constructible
