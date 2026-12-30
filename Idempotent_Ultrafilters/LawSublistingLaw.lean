module

public import Idempotent_Ultrafilters.LawSublistingProjection
public import Idempotent_Ultrafilters.LawLiteralMain

/-! # A single prescribed marginal for every child-closed sublisting

The pushforward is independent of the choice of an occurrence of each
term. In particular neither the mask nor the reservoir can influence
the projected law. No compilation or address witness for a sublisting
is needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law.Orbit Filter
open Law (Sample JointFinite)

variable {C L : Listing} {f : ℕ → ℕ} {ν : ProbabilityMeasure Sample}
    {π : ProbabilityMeasure Triple} {A : Mask} {X : Set ℕ}


variable {W N : Set V} {K : V} {R : Set ℕ}

namespace Reindex

/-- A realizer already forces repeated entries to have equal answers. -/
theorem agreement {z : Sample} {Y : Set ℕ} (a : Law.Realizes L.tests z Y) :
    Consistent L z.2 := by
  suffices ∀ t : Law.Term, ∀ i j, L.term i = t → L.term j = t → z.2 i = z.2 j from
    fun i j h => this _ i j h rfl
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    intro i j ei ej
    have eq : L.answers i z = L.answers j z := by
      funext n
      have p := (Circuit.child L i n).symm
      rw [ei,← ej,Circuit.child] at p
      unfold Listing.answers
      cases v : L.index i n <;> cases u : L.index j n <;> simp [v,u] at p ⊢
      rename_i b c
      have lt : L.term b < t := by
        apply Law.Term.child_lt (n := n)
        rw [← ei,Circuit.child,v]
        rfl
      exact ih _ lt b c rfl p.symm
    obtain ⟨x,hx⟩ := a.2 i
    obtain ⟨y,hy⟩ := a.2 j
    obtain ⟨m,hm,lt⟩ := a.1.exists_gt (max x y)
    rw [← hx m hm (le_trans (le_max_left _ _) lt.le),
      ← hy m hm (le_trans (le_max_right _ _) lt.le)]
    simp only [Listing.tests,ei,ej,eq]

end Reindex

namespace System.TestLaw

variable (law : TestLaw W N K R L ν)

include law

theorem consistent : ∀ᵐ z ∂ν.toMeasure, Consistent L z.2 := by
  obtain ⟨B,m,e,ok⟩ := law.bounded
  have b : ∀ᵐ z ∂ν.toMeasure, z ∈ B := (mem_ae_iff_prob_eq_one m).mpr e
  filter_upwards [b] with z hz
  obtain ⟨_,a⟩ := (ok z hz).1
  exact Reindex.agreement a

theorem marginal_eq {g : ℕ → ℕ} (same : ∀ i, L.term (f i) = L.term (g i)) :
    ν.map (Reindex.pull f) = ν.map (Reindex.pull g) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards [law.consistent] with z hz
  exact Prod.ext rfl (funext fun i => hz _ _ (same i))

/-- The same joint witness projects simultaneously along every
permitted map, even for overlapping sublistings. -/
theorem project_all {B : Set ℕ} (hb : B ∈ reals W) (hx : X ∈ reals W)
    (sx : X ⊆ R) (xi : X.Infinite) :
    ∃ ρ : ProbabilityMeasure Triple,
      ∀ (C : Listing) (f : ℕ → ℕ), (∀ i, C.term i = L.term (f i)) →
        Coupling C (ν.map (Reindex.pull f)).toMeasure (numbers ⁻¹' B)
          (ρ.map (Reindex.triple f)) ∧
        Meets C (numbers ⁻¹' B) (ρ.map (Reindex.triple f)) X := by
  obtain ⟨ρ,a,b,_⟩ := law.paired B hb X hx sx xi
  exact ⟨ρ,fun _ _ e => ⟨Reindex.coupling e a,Reindex.meets e a b⟩⟩

theorem sublisting {t : ℕ → Law.Term} (sub : ∀ i, t i ∈ range L.term)
    (cl : ∀ i n u, (t i).child n = some u → ∃ j, t j = u) :
    ∃ C : Listing, C.term = t ∧ ∃ μ : ProbabilityMeasure Sample, μ.map Prod.fst = Law.fair ∧
      (∀ f : ℕ → ℕ, (∀ i, t i = L.term (f i)) → μ = ν.map (Reindex.pull f)) ∧
      ∀ B ∈ reals W, ∀ X ∈ reals W, X ⊆ R → X.Infinite →
        ∃ ρ : ProbabilityMeasure Triple, Coupling C μ.toMeasure (numbers ⁻¹' B) ρ ∧
          Meets C (numbers ⁻¹' B) ρ X := by
  obtain ⟨C,eq⟩ := Listing.of_closed cl
  choose g hg using sub
  have b : ∀ i, C.term i = L.term (g i) := by intro i; rw [eq,hg]
  refine ⟨C,eq,ν.map (Reindex.pull g),?_,?_,?_⟩
  · rw [Law.Cube.map_map _ measurable_fst (Reindex.continuous _).measurable]
    exact law.fair
  · exact fun f e => law.marginal_eq fun i => (hg i).trans (e i)
  · intro B hb X hx sx xi
    obtain ⟨ρ,a⟩ := law.project_all hb hx sx xi
    exact ⟨_,a C g b⟩

end System.TestLaw

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
