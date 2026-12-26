module

public import Idempotent_Ultrafilters.RelAnalyticBase

/-!
# Simultaneous internal choice of approximating triples

All three coordinate sequences are coded in the domain. The last
coordinate is kept as a sequence of graph codes until its limit is taken.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Analytic

open ForcingName Set

variable {M : Set V} {P : Predicate} {X H : Set ℕ}

theorem rows (h : TransitiveZF M) (hc : DependentChoice M) (hd : Internal M P)
    (hx : X ∈ reals M) (hh : H ∈ reals M)
    (he : ∀ n : ℕ, Compatible M P (Xᶜ ∩ Iio n) (H ∩ Iio n)) :
    ∃ B Y : ℕ → Set ℕ, ∃ z : ℕ → ℕ → ℕ,
      omegaGraph (fun n => real (B n)) ∈ M ∧
      omegaGraph (fun n => real (Y n)) ∈ M ∧
      omegaGraph (fun n => real (codeGraph (z n))) ∈ M ∧
      ∀ n, Xᶜ ∩ Iio n ⊆ (B n)ᶜ ∧ H ∩ Iio n ⊆ Y n ∧
        Bounded (H ∩ Iio n) (z n) ∧ P (B n) (Y n) (z n) := by
  let R (n : ℕ) := Pass P (Xᶜ ∩ Iio n) (H ∩ Iio n)
  have rd {k : ℕ} {i : Env k → ℕ} {a b g : Env k → Set ℕ} (hi : Number M i)
      (ha : RealTerm M a) (hb : RealTerm M b) (hg : RealTerm M g) :
      Definable M fun v => R (i v) (a v) (b v) (g v) := by
    have initial (A : Set ℕ) (hA : A ∈ reals M) :
        RealTerm M fun v => A ∩ Iio (i v) := by
      have u : RealTerm M (fun _ : Env k => A) := Term.param hA
      have t : RealTerm M (fun v => Ici (i v)) := tailTerm h hi
      simpa only [sdiff_eq,compl_Ici] using diffReal h u t
    exact pass_def h hd (initial _ (compl_mem_reals h hx)) (initial _ hh) ha hb hg
  have i := (first M 1).num h
  have x := (Term.var M (1 : Fin 2)).toReal h
  have y := (first M 2).toReal h
  obtain ⟨B,hB,eB⟩ := choose_rows h hc
    (P := fun n a => ∃ b ∈ reals M, ∃ g ∈ reals M, R n a b g) (by
      apply exReal h
      apply exReal h
      exact rd i.lift.lift x.weaken.weaken y.weaken ((first M 3).toReal h)) he
  have a := omegaReal h hB i
  obtain ⟨Y,hY,eY⟩ := choose_rows h hc
    (P := fun n b => ∃ g ∈ reals M, R n (B n) b g) (by
      apply exReal h
      exact rd i.lift a.weaken x.weaken y) eB
  obtain ⟨g,hg,eg⟩ := choose_rows h hc (P := fun n => R n (B n) (Y n))
    (rd i a (omegaReal h hY i) x) eY
  choose z eq hz using fun n => (eg n).2.2.2
  refine ⟨B,Y,z,hB,hY,?_,fun n => ⟨(eg n).1,(eg n).2.1,?_,hz n⟩⟩
  · rwa [show (fun n => real (codeGraph (z n))) = (fun n => real (g n))
      from funext fun n => congrArg real (eq n)]
  · apply (code_iff _ _).mp
    rw [eq n]
    exact (eg n).2.2.1

end Idempotent_Ultrafilters.Universe.Rel.Analytic
