module

public import Idempotent_Ultrafilters.RelRestrict
public import Idempotent_Ultrafilters.RelFrontCompact

/-! # Projection of closed certificates over complementary coordinates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

open Selective (fill)
variable {c : V} {D A Y : Set ℕ}

/-- The existential coordinate is a binary sequence, shared between
the two certificates with opposite signs. -/
def Paired (M : Set V) (c : V) (D A Y : Set ℕ) :=
  ∃ Z ∈ reals M, Cube c (fill D A Z) Y ∧ Cube c (fill D A Zᶜ) Y

theorem paired_def (h : TransitiveZF M) (wc : c ∈ M) (md : D ∈ reals M)
    {k : ℕ} {a b : Env k → Set ℕ} (ha : RealTerm M a) (hb : RealTerm M b) :
    Definable M (fun v => Paired M c D (a v) (b v)) := by
  unfold Paired
  apply exReal h
  have z := (first M k).toReal h
  have d : RealTerm M (fun _ : Env (k+1) => D) := Term.param md
  exact (cube_def h (Term.param wc) (fill_term h d ha.weaken z) hb.weaken).and
    (cube_def h (Term.param wc) (fill_term h d ha.weaken (Cube.complement_term h z)) hb.weaken)

theorem Paired.mono {A' Y' : Set ℕ} (e : Paired M c D A Y) (ha : A ⊆ A') (hy : Y' ⊆ Y) :
    Paired M c D A' Y' := by
  obtain ⟨z,hz,a,b⟩ := e
  have f (x) : fill D A x ⊆ fill D A' x := union_subset_union (sdiff_subset_sdiff ha Subset.rfl)
    Subset.rfl
  exact ⟨z,hz,a.mono (f _) hy,b.mono (f _) hy⟩

private theorem paired_rows (h : TransitiveZF M) (hc : DependentChoice M)
    (wc : c ∈ M) (md : D ∈ reals M) (ma : A ∈ reals M) (my : Y ∈ reals M)
    (e : ∀ n, Paired M c D (A ∪ Ici n) (Y ∩ Iio n)) :
    ∃ Z : ℕ → Set ℕ, omegaGraph (fun n => real (Z n)) ∈ M ∧
      ∀ n, Cube c (fill D (A ∪ Ici n) (Z n)) (Y ∩ Iio n) ∧
        Cube c (fill D (A ∪ Ici n) (Z n)ᶜ) (Y ∩ Iio n) := by
  refine choose_rows h hc (P := fun n z => Cube c (fill D (A ∪ Ici n) z) (Y ∩ Iio n) ∧
    Cube c (fill D (A ∪ Ici n) zᶜ) (Y ∩ Iio n)) ?_ e
  have t : RealTerm M (fun v : Env 2 => Ici (num (v 0))) := tailTerm h ((first M 1).num h)
  have a : RealTerm M (fun _ : Env 2 => A) := Term.param ma
  have y : RealTerm M (fun _ : Env 2 => Y) := Term.param my
  have d : RealTerm M (fun _ : Env 2 => D) := Term.param md
  have b : RealTerm M (fun v : Env 2 => Y ∩ Iio (num (v 0))) := by
    simpa only [sdiff_eq,compl_Ici] using diffReal h y t
  have z := (Term.var M (1 : Fin 2)).toReal h
  exact (cube_def h (Term.param wc) (fill_term h d (Ramp.join h a t) z) b).and
    (cube_def h (Term.param wc) (fill_term h d (Ramp.join h a t) (Cube.complement_term h z)) b)

private theorem close_fill (h : TransitiveZF M) (hp : Mixed.FreeOn (reals M) p)
    {Z : ℕ → Set ℕ} {z : Set ℕ} (e : ∀ n, Cube c (fill D (A ∪ Ici n) (Z n)) (Y ∩ Iio n))
    (hz : ∀ i ∉ z, {n | i ∉ Z n} ∈ p) :
    Cube c (fill D A z) Y := by
  apply Front.closure h hp (fun n => fill D A (Z n))
  · intro n
    apply (e n).mono _ Subset.rfl
    rintro j (⟨ha|hk,hd⟩|hj)
    · exact Or.inl (Or.inl ⟨ha,hd⟩)
    · exact Or.inr hk
    · exact Or.inl (Or.inr hj)
  · intro i hi
    by_cases d : i ∈ D
    · simp only [fill,mem_union,mem_sdiff,mem_inter_iff,d,not_true_eq_false,and_false,
        false_or,and_true] at hi ⊢
      exact hz i hi
    · have a : i ∉ A := fun ha => hi (.inl ⟨ha,d⟩)
      simpa [fill,a,d] using hp.univ

theorem paired_compact (h : TransitiveZF M) (hc : DependentChoice M)
    (hp : Mixed.FreeOn (reals M) p) (wp : family p ∈ M) (wc : c ∈ M) (md : D ∈ reals M)
    (ma : A ∈ reals M) (my : Y ∈ reals M)
    (e : ∀ n, Paired M c D (A ∪ Ici n) (Y ∩ Iio n)) : Paired M c D A Y := by
  obtain ⟨Z,hZ,a⟩ := paired_rows h hc wc md ma my e
  obtain ⟨z,hz,l,r⟩ := Front.bit_limit h hp wp hZ
  refine ⟨z,hz,close_fill h hp (Z := Z) (fun n => (a n).1) l,
    close_fill h hp (Z := fun n => (Z n)ᶜ) (fun n => (a n).2) ?_⟩
  intro i hi
  simpa using r i (not_not.mp hi)

end Idempotent_Ultrafilters.Universe.Rel
