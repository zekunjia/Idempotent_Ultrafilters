module

public import Idempotent_Ultrafilters.RelAnalyticTree
public import Idempotent_Ultrafilters.RelWitness

/-! # Projection and real preservation for coded analytic relations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

namespace Analytic

variable {P : Predicate} {N : Set V}

/-- Projection with the Baire-space witness required to be internal. -/
def Projects (M : Set V) (P : Predicate) (A Y : Set ℕ) : Prop :=
  ∃ z : ℕ → ℕ, MapCode M z ∧ P A Y z

theorem projects_iff (h : TransitiveZF M) (hn : TransitiveZF N)
    (e : reals M = reals N) (P : Predicate) (A Y : Set ℕ) :
    Projects M P A Y ↔ Projects N P A Y := by
  simp only [Projects, MapCode, graph_iff h, graph_iff hn, e]

theorem projects_def (h : TransitiveZF M) (hd : Internal M P)
    {k : ℕ} {a b : Env k → Set ℕ} (ha : RealTerm M a) (hb : RealTerm M b) :
    Definable M fun v => Projects M P (a v) (b v) := by
  have d : Definable M (fun v => ∃ g ∈ reals M, ∃ z : ℕ → ℕ,
      codeGraph z = g ∧ P (a v) (b v) z) := by
    apply exReal h
    exact hd ha.weaken hb.weaken ((first M k).toReal h)
  apply d.congr
  intro v _
  constructor
  · rintro ⟨_,hg,z,rfl,hz⟩
    exact ⟨z,(graph_iff h).mpr hg,hz⟩
  · rintro ⟨z,hz,e⟩
    exact ⟨_,(graph_iff h).mp hz,z,rfl,e⟩

open Binary

theorem negative_def (h : TransitiveZF M) {J : Mixed.Family} (hj : EndpointIdeal M J)
    {k : ℕ} {a y : Env k → Set ℕ} (ha : RealTerm M a) (hy : RealTerm M y) :
    Definable M fun v => (high ⁻¹' y v) ∩ a v ∈ J := by
  have t := interReal h (preimage_term h (high_mem h) hy) ha
  exact (t.mem (Term.param hj.internal)).congr fun _ _ => mem_family

/-- Restrict to infinite reservoirs and use the ideal itself for the
negative relation. Only the positive relation needs a projection code. -/
theorem witness_code (h : TransitiveZF M) {J : Mixed.Family} (hj : EndpointIdeal M J)
    (hd : Internal M P) :
    ∃ Γ : Bool → V, (∀ e, Γ e ∈ M) ∧
      ∀ e, ∀ A ∈ reals M, ∀ Y ∈ reals M, RelWitness Γ e A Y ↔
        Y.Infinite ∧ (if e then Projects M P A Y else (high ⁻¹' Y) ∩ A ∈ J) := by
  let R (e : Bool) (A Y : Set ℕ) :=
    Y.Infinite ∧ (if e then Projects M P A Y else (high ⁻¹' Y) ∩ A ∈ J)
  have d (e : Bool) : ∃ c ∈ M, ∀ A ∈ reals M, ∀ Y ∈ reals M,
      ZFSet.pair (real A) (real Y) ∈ c ↔ R e A Y := by
    apply Pure.stem_table h
    intro k a y ha hy
    apply (infinite_def h hy).and
    cases e
    · exact negative_def h hj ha hy
    · exact projects_def h hd ha hy
  choose Γ hΓ eΓ using d
  exact ⟨Γ,hΓ,eΓ⟩

end Analytic

end Idempotent_Ultrafilters.Universe.Rel
