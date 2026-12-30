module

public import Idempotent_Ultrafilters.RegularLebesgueCompletion
public import Idempotent_Ultrafilters.CollapseDyadic

/-!
# Completed fair-coin measurability in the collapse models

Real codes and the countable sequence witnessing the null gap
belong to the model. All representatives sandwiched between such
bounds are measurable for the completion and determine a single
ambient almost-everywhere class. One can prescribe the exact trace
on the model's reals within that class.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue

open ForcingName Set MeasureTheory

variable {M : Set V} {A : Mixed.Family} {S T : Set (ℕ → Bool)}

/-- The ambient representatives compatible with model-coded Borel bounds. -/
def Represents (M : Set V) (A : Mixed.Family) (S : Set (ℕ → Bool)) : Prop :=
  ∃ F G, BorelHulls M A F G ∧ F ⊆ S ∧ S ⊆ G

theorem Represents.measurable (r : Represents M A S) : NullMeasurableSet S coin := by
  obtain ⟨_,_,d,l,u⟩ := r
  exact (d.completed l u).1

theorem Represents.unique (r : Represents M A S) (t : Represents M A T)
    (h : TransitiveZF M) (dc : DependentChoice M) :
    S =ᵐ[coin] T ∧ coin.completion S = coin.completion T := by
  obtain ⟨_,_,d,l,u⟩ := r
  obtain ⟨_,_,e,l',u'⟩ := t
  exact d.unique e h dc l u l' u'

/-- The model's own family is the exact trace of a completed measurable
set, constrained on the entire Cantor space by model-coded envelopes. -/
structure Completed (M : Set V) (A : Mixed.Family) : Prop where
  internal : family A ∈ M
  compact_open : CompactOpen M A
  sequence : ∃ s : ℕ → V, omegaGraph s ∈ M ∧
    (∀ j, enough M A j (s j)) ∧
    (∀ j, coin.real (uncovered M (s j)) ≤ Mass.frac 1 j) ∧
    BorelHulls M A (hull M s true) (hull M s false)ᶜ
  realization : ∃ S, Represents M A S ∧ NullMeasurableSet S coin ∧
    (∀ x, bits x ∈ A ↔ bits x ∈ reals M ∧ x ∈ S) ∧
    ∀ T, Represents M A T → T =ᵐ[coin] S ∧ coin.completion T = coin.completion S

theorem completed_iff (h : TransitiveZF M) (dc : DependentChoice M) (ma : family A ∈ M) :
    Completed M A ↔ Regular M A := by
  constructor
  · intro a
    obtain ⟨_,⟨_,_,d,_,_⟩,_⟩ := a.realization
    exact d.regular h dc
  intro r
  have seq := envelopes h dc ma r
  refine ⟨ma,(compact_open_iff h dc ma).mp r,seq,?_⟩
  obtain ⟨_,_,_,_,d⟩ := seq
  obtain ⟨S,l,u,t,m,_⟩ := d.representative
  have a : Represents M A S := ⟨_,_,d,l,u⟩
  refine ⟨S,a,m,?_,fun _ b => b.unique a h dc⟩
  intro x
  constructor
  · intro y
    have mx : bits x ∈ reals M := h.transitive ma (mem_family.mpr y)
    exact ⟨mx,(t x mx).mpr y⟩
  · rintro ⟨mx,y⟩
    exact (t x mx).mp y

end Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Dyadic.Lebesgue

variable {M D : Set V} {K : V} {G : Set (P K)}

theorem inner_lebesgue (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := realInner ((site h e.height).ext G)
    ∀ A, family A ∈ N → Completed N A := by
  intro N A ma
  have m := models e h hc hg
  exact (completed_iff m.lower m.dependent ma).mpr (inner_regular e h hm hc hg A ma)

theorem over_reals_lebesgue (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := RelativeL.overReals ((site h e.height).ext G)
    ∀ A, family A ∈ N → Completed N A := by
  intro N A ma
  have m := models e h hc hg
  have n := RelativeL.least_reals m.outer
  have dc := n.dependent m.outer (m.choice.dependentChoice m.outer)
  exact (completed_iff n.zf dc ma).mpr (over_reals_regular e h hm hc hg A ma)

end Idempotent_Ultrafilters.Universe.Collapse
