module

public import Idempotent_Ultrafilters.MassLimit
public import Idempotent_Ultrafilters.FineFilter
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# External ultrafilters with prescribed internal traces

The external extension makes arbitrary additional decisions, but all
decisions on the internal algebra are already fixed by the model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open Filter ForcingName

variable {M : Set V} {F U D A : V}

/-- Extend the coded ultrafilter to the full ambient universe. -/
theorem realize (mf : F ∈ M) (mu : U ∈ M) (hu : Fine.Ultra M F U) :
    ∃ u : Ultrafilter V, Trace M u.toFilter ∧ (∀ T ∈ U, ∀ᶠ i in u, i ∈ T) ∧
      ∀ T ∈ M, T ⊆ F → (T ∈ U ↔ ∀ᶠ i in u, i ∈ T) := by
  have b : IsBasis (fun T => T ∈ U) (fun T : V => {i : V | i ∈ T}) := by
    refine ⟨⟨F,hu.univ⟩,?_⟩
    intro x y hx hy
    exact ⟨x ∩ y,hu.inter hx hy,fun _ hz => ZFSet.mem_inter.mp hz⟩
  have : NeBot b.filter := b.hasBasis.neBot_iff.mpr fun ht => hu.nonempty ht
  obtain ⟨u,le⟩ := Ultrafilter.exists_le b.filter
  have incl (T) (ht : T ∈ U) : ∀ᶠ i in u, i ∈ T :=
    le (b.hasBasis.mem_of_mem ht)
  have agree (T) (ht : T ∈ M) (st : T ⊆ F) : T ∈ U ↔ ∀ᶠ i in u, i ∈ T := by
    refine ⟨incl T,fun e => ?_⟩
    rcases hu.decide T ht st with yes|no
    · exact yes
    · obtain ⟨i,hi,hc⟩ := (e.and (incl _ no)).exists
      exact ((ZFSet.mem_sdiff.mp hc).2 hi).elim
  exact ⟨u,⟨F,mf,U,mu,incl F hu.univ,agree⟩,incl,agree⟩

/-- An internal directed family gives a traceable ultrafilter meeting
each of its constraints. -/
theorem extend (h : TransitiveZF M) (hc : InternalChoice M) (mf : F ∈ M)
    (md : D ∈ M) (sd : ∀ x ∈ D, x ⊆ F) (d : Fine.Basis D) :
    ∃ u : Ultrafilter V, Trace M u.toFilter ∧ (∀ᶠ i in u, i ∈ F) ∧
      ∀ T ∈ D, ∀ᶠ i in u, i ∈ T := by
  obtain ⟨U,mu,du,hu⟩ := Fine.extend h hc mf md sd d
  obtain ⟨u,tr,incl,_⟩ := realize mf mu hu
  exact ⟨u,tr,incl _ hu.univ,fun T ht => incl T (du ht)⟩

/-- Fineness for all members of a set, with an internal trace on the
domain of its finite subsets. -/
theorem fine (h : TransitiveZF M) (hc : InternalChoice M) (ha : A ∈ M) :
    ∃ u : Ultrafilter V, Trace M u.toFilter ∧ (∀ᶠ i in u, i ⊆ A ∧ FiniteV i) ∧
      ∀ a ∈ A, ∀ᶠ i in u.toFilter, a ∈ i := by
  obtain ⟨F,mf,U,mu,ef,hu,cones⟩ := Fine.exists_fine h hc ha
  obtain ⟨u,tr,incl,_⟩ := realize mf mu hu
  refine ⟨u,tr,(incl _ hu.univ).mono fun i => (ef i).mp,?_⟩
  intro a ea
  have sa : ({a} : V) ⊆ A := fun _ e => (ZFSet.mem_singleton.mp e).symm ▸ ea
  have fa : FiniteV ({a} : V) := by simp [FiniteV]
  exact (incl _ (cones _ ((ef _).mpr ⟨sa,fa⟩))).mono fun _ e =>
    (ZFSet.mem_sep.mp e).2 (ZFSet.mem_singleton.mpr rfl)

end Idempotent_Ultrafilters.Universe.Mass
