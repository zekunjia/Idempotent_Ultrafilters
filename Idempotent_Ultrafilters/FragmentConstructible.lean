module

public import Idempotent_Ultrafilters.FragmentLocal
public import Idempotent_Ultrafilters.FragmentPlain
public import Idempotent_Ultrafilters.BasisPointwise

/-! # Definability inside models with constructible reals -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Set Filter

variable {M N : Set V}

open RelativeL

/-- Every real *of the model* is constructible there. -/
def ConstructibleReals (M : Set V) : Prop :=
  ∀ X ∈ reals M, real X ∈ build M ∅

def precedes (X Y : Set ℕ) : Prop := Compare Key (real X) (real Y)

theorem ConstructibleReals.seen (c : ConstructibleReals M) (h : TransitiveZF M)
    (X) (mx : X ∈ reals M) : Seen M (real X) :=
  key_exists h (c X mx)

theorem ConstructibleReals.order (c : ConstructibleReals M) (h : TransitiveZF M)
    (hc : DependentChoice M) : Mixed.PlainOrderOn (reals M) precedes := by
  apply plain (P := Earlier) h hc (earlier (Expr.var 0) (Expr.var 1))
  · filter_upwards [closed] with _ d _ _ _ _ e using e.sound d
  · exact fun _ _ Y my e => ((c.seen h Y my).contains (at_zf closed h) e).1

theorem ConstructibleReals.small (c : ConstructibleReals M) (h : TransitiveZF M)
    (hc : DependentChoice M) :
    ∀ Y ∈ reals M, ∃ f : ℕ → Set ℕ, omegaGraph (fun i => real (f i)) ∈ M ∧
      ∀ X ∈ reals M, precedes X Y → ∃ i, f i = X := by
  apply initial_segments (P := fun D _ y => Seen D y) h hc (Fragment.seen (Expr.var 1))
  · filter_upwards [closed] with _ d _ _ s _ _ e using (s.contains d e).2
  · exact c.seen h

theorem ConstructibleReals.idempotent (c : ConstructibleReals M) (h : TransitiveZF M)
    (hc : DependentChoice M) : HasPlainIdempotent M := by
  have t (X) (mx : X ∈ reals M) : ∃ a p, Key a p (real X) := by
    obtain ⟨a,_,p,_,k⟩ := c.seen h X mx
    exact ⟨a,p,k⟩
  exact plain_of_short_rel h (c.order h hc) (compare_wf valid t)
    (compare_tri valid unique t) (compare_trans valid) (c.small h hc)

theorem ConstructibleReals.no_witness (c : ConstructibleReals M) (h : TransitiveZF M)
    (hc : DependentChoice M) : ¬ HasWitness M :=
  (c.idempotent h hc).no_witness

/-- The real quantifiers range over the real sort of M, not all
external reals. The theorem imposes no external countability condition. -/
theorem of_constructible (h : TransitiveZF M) (hc : DependentChoice M)
    (hl : build M ∅ = M) : HasPlainIdempotent M ∧ ¬ HasWitness M := by
  have c : ConstructibleReals M := fun _ hx => hl.symm ▸ (mem_reals.mp hx)
  have e := c.idempotent h hc
  exact ⟨e,e.no_witness⟩

end Idempotent_Ultrafilters.Universe.Fragment
