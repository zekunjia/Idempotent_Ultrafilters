module

public import Idempotent_Ultrafilters.RelPaired

/-! # Encoding projection by finite obstructions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

open Selective (fill)
variable {c : V} {D : Set ℕ}

/-- From a definable monotone relation, retain exactly the finite
obstructions. Only closure along internal approximations is required. -/
theorem cube_of_compact (h : TransitiveZF M) {P : Set ℕ → Set ℕ → Prop}
    (d : Definable M fun v : Env 2 => P (asReal (v 0))ᶜ (asReal (v 1)))
    (mono : ∀ A ∈ reals M, ∀ B ∈ reals M, ∀ X ∈ reals M, ∀ Y ∈ reals M,
      P A X → A ⊆ B → Y ⊆ X → P B Y)
    (compact : ∀ A ∈ reals M, ∀ X ∈ reals M,
      (∀ n, P (A ∪ Ici n) (X ∩ Iio n)) → P A X) :
    ∃ c ∈ M, ∀ A ∈ reals M, ∀ X ∈ reals M, Cube c A X ↔ P A X := by
  obtain ⟨c,wc,ce⟩ := Cube.pair_graph h (P := fun s t => ¬ P sᶜ t) d.neg
  refine ⟨c,wc,?_⟩
  intro A ha X hx
  constructor
  · intro e
    apply compact _ ha _ hx
    intro n
    let s := (A ∪ Ici n)ᶜ
    have fs : s.Finite := (finite_Iio n).subset fun i hi =>
      mem_Iio.mpr (lt_of_not_ge fun hn => hi (.inr hn))
    have ft : (X ∩ Iio n).Finite := (finite_Iio n).subset inter_subset_right
    by_contra hn
    apply e _ _ fs ft _ (fun _ hs a => hs (.inl a)) inter_subset_left
    apply (ce _ (Two.finite_real h fs) _ (Two.finite_real h ft)).mpr
    simpa [s] using hn
  · intro e s t fs ft hc hs ht
    exact (ce _ (Two.finite_real h fs) _ (Two.finite_real h ft)).mp hc
      (mono A ha _ (compl_mem_reals h (Two.finite_real h fs)) X hx _ (Two.finite_real h ft)
        e (fun _ a b => hs b a) ht)

theorem paired_code (h : TransitiveZF M) (hc : DependentChoice M)
    (hp : Mixed.FreeOn (reals M) p) (wp : family p ∈ M) (wc : c ∈ M) (md : D ∈ reals M) :
    ∃ b ∈ M, ∀ A ∈ reals M, ∀ X ∈ reals M, Cube b A X ↔ Paired M c D A X :=
  cube_of_compact h (P := Paired M c D)
    (paired_def h wc md (Cube.complement_term h ((first M 1).toReal h))
      ((Term.var M (1 : Fin 2)).toReal h))
    (fun _ _ _ _ _ _ _ _ e => e.mono)
    (fun _ ha _ hx => paired_compact h hc hp wp wc md ha hx)

end Idempotent_Ultrafilters.Universe.Rel
