module

public import Idempotent_Ultrafilters.MassApprox
public import Idempotent_Ultrafilters.UniverseSmallUnion

/-! # An internal sequence of uniform approximants to a family of events -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName

variable {M : Set V} {d : Space M} {A U : V}

theorem UpperHull.near_def (e : d.UpperHull A U) (mu : U ∈ M)
    {k : ℕ} {i : Env k → ℕ} {a : Env k → V} (hi : Number M i) (ha : Term M a) :
    Definable M fun v => d.Near U (i v) (a v) := by
  have h := d.model
  have r := Cut.fraction h (i := fun _ => 1) (Term.param (nat_mem_model h 1)) hi.lift
  have c := constant_term h ha.weaken
  have b := first M k
  have d₁ : Definable M fun v => ∀ s ∈ U,
      mass d.C d.w (diff s (constant (a v))) < frac 1 (i v) := by
    apply Tower.ball h (Term.param mu)
    exact (mass_internal h d.alg d.charge (diff_term h b c)).lt r h
  have d₂ : Definable M fun v => ∃ s ∈ U,
      mass d.C d.w (diff (constant (a v)) s) < frac 1 (i v) := by
    apply Tower.bex h (Term.param mu)
    exact (mass_internal h d.alg d.charge (diff_term h c b)).lt r h
  apply ((ha.mem (Term.param d.alg.family)).and (d₁.and d₂)).congr
  intro v _
  apply and_congr_right
  intro ca
  have sc := constant_stream h d.alg d.charge ca
  apply and_congr
  · refine forall_congr' fun s => forall_congr' fun hs => ?_
    rw [(((e _).mp hs).1.2.diff sc h d.alg d.charge).mass_eq]
    rfl
  · refine exists_congr fun s => and_congr_right fun hs => ?_
    rw [(sc.diff ((e _).mp hs).1.2 h d.alg d.charge).mass_eq]
    rfl

theorem UpperHull.sequence (e : d.UpperHull A U) (mu : U ∈ M) (hc : DependentChoice M) :
    ∃ a : ℕ → V, omegaGraph a ∈ M ∧ ∀ n, d.Near U n (a n) :=
  choose_sequence d.model hc (P := d.Near U)
    (e.near_def mu ((first M 1).num d.model) (Term.var M (1 : Fin 2))) e.near

end Idempotent_Ultrafilters.Universe.Mass.Space
