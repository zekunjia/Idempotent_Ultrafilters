module

public import Idempotent_Ultrafilters.LevelOrder
public import Idempotent_Ultrafilters.LevelMap
public import Idempotent_Ultrafilters.LevelValue
public import Mathlib.Order.InitialSeg

/-!
# Invariance of finite definitions under initial-segment embeddings

Below an embedded level every valid definition is a renaming from
the smaller order. Induction on the level therefore identifies the
entire quantifier domain as well as each parameter value.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

variable {I J : Type} [LinearOrder I] [LinearOrder J]

theorem Name.valid_initial (f : I ≤i J) (t : Name I) :
    (t.map f).Valid ↔ t.Valid :=
  Name.valid_map f.toOrderEmbedding t

theorem Name.before_initial (f : I ≤i J) (t u : Name I) :
    (t.map f).Before (u.map f) ↔ t.Before u :=
  Name.before_map f.toOrderEmbedding t u

theorem Name.pullback (f : I ≤i J) {t : Name J} (ht : t.Valid) {i : I}
    (hl : t.level ≤ f i) : ∃ u : Name I, u.Valid ∧ u.map f = t := by
  have hr : t.level ∈ Set.range f := by
    rcases hl.eq_or_lt with e | e
    · exact ⟨i,e.symm⟩
    · exact f.mem_range_of_rel e
  obtain ⟨u,hu⟩ := Name.range_of_level f.toOrderEmbedding
    (fun _ _ h => f.mem_range_of_rel h) ht hr
  exact ⟨u,(Name.valid_initial f u).mp (hu.symm ▸ ht),hu⟩

variable [WellFoundedLT I] [WellFoundedLT J]

private theorem earlier_step (f : I ≤i J) (i : I)
    (ih : ∀ t : Name I, t.level < i → t.Valid → value (t.map f) = value t) :
    earlier (f i) = earlier i := by
  ext z
  constructor
  · rintro ⟨t,ht,hl,rfl⟩
    obtain ⟨u,hu,rfl⟩ := Name.pullback f ht hl.le
    rw [Name.map_level] at hl
    have e := f.map_rel_iff.mp hl
    exact ⟨u,hu,e,(ih u e hu).symm⟩
  · rintro ⟨u,hu,hl,rfl⟩
    refine ⟨u.map f,(Name.valid_initial f u).mpr hu,?_,ih u hl hu⟩
    rw [Name.map_level]
    exact f.map_rel_iff.mpr hl

theorem value_map (f : I ≤i J) {t : Name I} (ht : t.Valid) :
    value (t.map f) = value t := by
  induction t using (Name.before_wf (I := I)).induction with
  | h t ih =>
    have step (u : Name I) (hl : u.level < t.level) := ih u (Or.inl hl)
    have ee := earlier_step f t.level step
    have ep : (t.map f).params.map value = t.params.map value := by
      rw [Name.map_params,List.map_map]
      apply List.map_congr_left
      intro u hu
      exact step u (Name.params_lt ht hu).2 (Name.params_lt ht hu).1
    apply ZFSet.ext
    intro z
    rw [mem_value ((Name.valid_initial f t).mpr ht),mem_value ht,
      Name.map_level,ee,Name.map_form,ep]

theorem earlier_map (f : I ≤i J) (i : I) : earlier (f i) = earlier i :=
  earlier_step f i fun _ _ ht => value_map f ht

theorem domain_mono (f : I ≤i J) : domain I ⊆ domain J := by
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨t.map f,(Name.valid_initial f t).mpr ht,value_map f ht⟩

end Idempotent_Ultrafilters.Constructible
