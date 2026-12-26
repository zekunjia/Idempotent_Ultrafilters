module

public import Idempotent_Ultrafilters.RelCube
public import Idempotent_Ultrafilters.PureSelectors

/-!
# Finite separation of opposite compact certificates

If no finite separating test is available along a large support,
choose a coded sequence of simultaneous counterexamples. Taking its
coordinatewise limit in the same ultrafilter yields two incompatible
certificates in the original domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Front

open ForcingName Set

variable {M : Set V} {p r : Mixed.Family} {c : V} {H X : Set ℕ}

def Certified (M : Set V) (c : V) (s : Set ℕ) : Prop :=
  ∃ k : ℕ, ∀ X ∈ reals M, Cube c (X ∪ Ici k) s → ¬ Cube c (Xᶜ ∪ Ici k) s

private theorem compact_rows (h : TransitiveZF M) (hc : DependentChoice M)
    (wc : c ∈ M) (wh : H ∈ reals M) (he : ∀ n, ¬ Certified M c (H ∩ Iio n)) :
    ∃ U : ℕ → Set ℕ, omegaGraph (fun n => real (U n)) ∈ M ∧
      ∀ n, Cube c (U n ∪ Ici n) (H ∩ Iio n) ∧ Cube c ((U n)ᶜ ∪ Ici n) (H ∩ Iio n) := by
  let P (n : ℕ) (A : Set ℕ) :=
    Cube c (A ∪ Ici n) (H ∩ Iio n) ∧ Cube c (Aᶜ ∪ Ici n) (H ∩ Iio n)
  apply choose_rows h hc (P := P)
  · have n := (first M 1).num h
    have t : RealTerm M (fun v : Env 2 => Ici (num (v 0))) := tailTerm h n
    have x := (Term.var M (1 : Fin 2)).toReal h
    have a : RealTerm M (fun _ : Env 2 => H) := Term.param wh
    have b : RealTerm M (fun v : Env 2 => H ∩ Iio (num (v 0))) := by
      simpa only [sdiff_eq,compl_Ici] using diffReal h a t
    exact (cube_def h (Term.param wc) (Ramp.join h x t) b).and
      (cube_def h (Term.param wc) (Ramp.join h (Cube.complement_term h x) t) b)
  · intro n
    by_contra hn
    exact he n ⟨n,fun x hx hx' hx'' => hn ⟨x,hx,hx',hx''⟩⟩

theorem closure (h : TransitiveZF M) (hp : Mixed.FreeOn (reals M) p)
    (U : ℕ → Set ℕ) (hu : ∀ n, Cube c (U n ∪ Ici n) (H ∩ Iio n))
    (hx : ∀ i ∉ X, {n | i ∉ U n} ∈ p) : Cube c X H := by
  intro s t hs ht e hsx hty
  obtain ⟨k,hk⟩ := (hs.union ht).bddAbove
  have ht' := Pure.tail h hp k
  have ha := Pure.finite_intersection hp hs (fun i => {n | i ∉ U n})
    (fun i hi => hx i (hsx hi))
  obtain ⟨n,hn,hn'⟩ := free_disjoint hp ht' ha
  apply hu n s t hs ht e
  · intro i hi hmem
    exact (hn' i hi) (hmem.resolve_right fun he => (lt_of_le_of_lt (hk (Or.inl hi)) hn).not_ge he)
  · exact fun _ hi => ⟨hty hi,lt_of_le_of_lt (hk (Or.inr hi)) hn⟩

theorem bit_trace (h : TransitiveZF M) {U : ℕ → Set ℕ}
    (hu : omegaGraph (fun n => real (U n)) ∈ M) {k : ℕ} {i : Env k → ℕ}
    (hi : Number M i) : RealTerm M fun v => {n | i v ∈ U n} :=
  realAbstraction h (fun v n => i v ∈ U n)
    (FilterTest.digit hi.lift (omegaReal h hu ((first M k).num h)))

theorem bit_limit (h : TransitiveZF M) (hp : Mixed.FreeOn (reals M) p) (wp : family p ∈ M)
    {U : ℕ → Set ℕ} (hu : omegaGraph (fun n => real (U n)) ∈ M) :
    ∃ X ∈ reals M, (∀ i ∉ X, {n | i ∉ U n} ∈ p) ∧ ∀ i ∈ X, {n | i ∈ U n} ∈ p := by
  let X := {i | {n | i ∈ U n} ∈ p}
  have hx : X ∈ reals M := by
    have d := bit_trace h hu ((first M 0).num h)
    exact (realAbstraction h (fun _ : Env 0 => fun i => {n | i ∈ U n} ∈ p)
      ((d.mem (Term.param wp)).congr fun _ _ => mem_family)).closed Fin.elim0
        (fun i => Fin.elim0 i)
  refine ⟨X,hx,?_,fun _ e => e⟩
  intro i hi
  have hi' : {n | i ∈ U n} ∈ reals M :=
    (bit_trace h hu (i := fun _ : Env 0 => i) (Term.param (nat_mem_model h i))).closed
      Fin.elim0 (fun j => Fin.elim0 j)
  exact (hp.either _ hi').resolve_left hi

theorem finite_separation (h : TransitiveZF M) (hc : DependentChoice M)
    (hp : Mixed.FreeOn (reals M) p) (wp : family p ∈ M) (hr : IsUF M r)
    (wc : c ∈ M) (e : ∀ X ∈ reals M, X ∈ r ↔ ∃ Y ∈ p, Cube c X Y)
    (hh : H ∈ p) : ∃ n, Certified M c (H ∩ Iio n) := by
  by_contra! he
  obtain ⟨U,hu,hu'⟩ := compact_rows h hc wc (hp.subset hh) he
  obtain ⟨X,hx,l,r⟩ := bit_limit h hp wp hu
  have left : Cube c X H := by
    apply closure h hp U (fun n => (hu' n).1)
    intro i hi
    exact l i hi
  have right : Cube c Xᶜ H := by
    apply closure h hp (fun n => (U n)ᶜ) (fun n => (hu' n).2)
    intro i hi
    have hi' := r i (not_not.mp hi)
    simpa using hi'
  exact (hr.compl_iff hx).mp ((e _ (compl_mem_reals h hx)).mpr ⟨H,hh,right⟩)
    ((e X hx).mpr ⟨H,hh,left⟩)

end Idempotent_Ultrafilters.Universe.Rel.Front
