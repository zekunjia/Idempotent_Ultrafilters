module

public import Idempotent_Ultrafilters.LevelLeast
public import Idempotent_Ultrafilters.LeastBasis
public import Idempotent_Ultrafilters.UniverseReals

/-!
# A short well-order from countable presentations

The order is defined by existence of a countable presentation of a
comparison. For a fixed upper real, every presentation containing it
suffices to check all predecessors. This both bounds the initial segment
and rules out infinite descent.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Universe

def Rel (X Y : Set ℕ) : Prop :=
  ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Countable I),
    ComesFirst I (real X) (real Y)

variable {I : Type} [LinearOrder I] [WellFoundedLT I] [Countable I]
  {X Y Z : Set ℕ}

theorem rel_iff (hy : real Y ∈ domain I) : Rel X Y ↔ ComesFirst I (real X) (real Y) := by
  refine ⟨?_,fun e => ⟨I,inferInstance,inferInstance,inferInstance,e⟩⟩
  rintro ⟨J,o,w,_,e⟩
  rcases InitialSeg.total (α := I) (β := J) (· < ·) (· < ·) with f | f
  · exact (comesFirst_iff f hy).mp e
  · exact e.mono f

theorem rel_trans (h : Rel X Y) (g : Rel Y Z) : Rel X Z := by
  obtain ⟨J,o,w,c,e⟩ := g
  exact ⟨J,o,w,c,((rel_iff e.left).mp h).trans e⟩

theorem rel_small (hy : real Y ∈ domain I) : {X | Rel X Y}.Countable := by
  apply ((Set.countable_range (value (I := I))).preimage real_inj).mono
  intro X hx
  obtain ⟨t,_,e⟩ := ((rel_iff hy).mp hx).left
  exact ⟨t,e⟩

theorem rel_acc {t : Name I} (ht : t.Valid) (he : value t = real Y) : Acc Rel Y := by
  induction t using (Name.before_wf (I := I)).induction generalizing Y with
  | h t ih =>
    have hy : real Y ∈ domain I := ⟨t,ht,he⟩
    refine Acc.intro _ (fun X hx => ?_)
    obtain ⟨_,u,hu,eu,b⟩ := (rel_iff hy).mp hx
    exact ih u (b t ht he) hu eu

theorem rel_tri (hx : real X ∈ domain I) (hy : real Y ∈ domain I) :
    Rel X Y ∨ X = Y ∨ Rel Y X := by
  rw [rel_iff hy,rel_iff hx,← real_inj.eq_iff]
  exact comesFirst_tri hx hy

theorem rel_short (h : ∀ X : Set ℕ,
    ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Countable I),
      real X ∈ domain I) : Bases.Short Rel := by
  refine ⟨WellFounded.intro ?_,?_,fun e g => rel_trans e g,?_⟩
  · intro A
    obtain ⟨J,o,w,c,t,ht,et⟩ := h A
    exact rel_acc ht et
  · intro A B
    obtain ⟨J,o,w,c,ha⟩ := h A
    obtain ⟨K,o',w',c',hb⟩ := h B
    rcases InitialSeg.total (α := J) (β := K) (· < ·) (· < ·) with f | f
    · exact rel_tri (domain_mono f ha) hb
    · exact rel_tri ha (domain_mono f hb)
  · intro A
    obtain ⟨J,o,w,c,ha⟩ := h A
    exact rel_small ha

end Idempotent_Ultrafilters.Constructible
