module

public import Idempotent_Ultrafilters.MassApproxBound
public import Idempotent_Ultrafilters.SampleCardCodes
public import Idempotent_Ultrafilters.UniverseChoicePicks

/-! # Uniformly choosing event representatives for the rows of a table -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName

variable {M : Set V} (d : Space M) {T : V}

/-- The n-th section contains only codes of positive conditions,
regardless of other objects in the table. -/
noncomputable def sectionSet (T : V) (n : ℕ) := d.site.region T (nat n)

@[simp] theorem code_sectionSet (T : V) (n : ℕ) (p : d.P) :
    d.site.code p ∈ d.sectionSet T n ↔ ZFSet.pair (d.site.code p) (nat n) ∈ T :=
  d.site.code_region T (nat n) p

theorem sectionSet_term {k : ℕ} {t : Env k → V} {n : Env k → ℕ}
    (ht : Term M t) (hn : Number M n) :
    Term M (fun v => d.sectionSet (t v) (n v)) :=
  d.site.region_term d.model ht hn

theorem sectionSet_mem (ht : T ∈ M) (n : ℕ) : d.sectionSet T n ∈ M :=
  d.site.region_mem d.model ht (nat_mem_model d.model n)

theorem sectionSet_event (T : V) (n : ℕ) : ∀ s ∈ d.sectionSet T n, d.Event s := by
  intro s hs
  unfold sectionSet Site.region at hs
  obtain ⟨p,rfl⟩ := (d.site.elements s).mp (ZFSet.mem_sep.mp hs).1
  exact ⟨(d.unpack p).mem,(d.unpack p).stream⟩

theorem rows_dc (dc : DependentChoice M) (ht : T ∈ M) :
    ∃ f : ℕ → V, omegaGraph f ∈ M ∧ ∀ n, d.Least (d.sectionSet T n) (f n) := by
  apply choose_sequence d.model dc (P := fun n s => d.Least (d.sectionSet T n) s)
  · have i := (first M 1).num d.model
    exact d.least_def (d.sectionSet_term (Term.param ht) i) (Term.var M (1 : Fin 2))
      (fun _ _ => d.sectionSet_event _ _)
  · intro n
    obtain ⟨s,hs⟩ := d.supremum dc (d.sectionSet_mem ht n) (d.sectionSet_event T n)
    exact ⟨s,hs.1.1,hs⟩

theorem rows (hc : InternalChoice M) (ht : T ∈ M) :
    ∃ f : ℕ → V, omegaGraph f ∈ M ∧ ∀ n, d.Least (d.sectionSet T n) (f n) :=
  d.rows_dc ((hc.picks d.model).dependentChoice d.model) ht

end Idempotent_Ultrafilters.Universe.Mass.Space
