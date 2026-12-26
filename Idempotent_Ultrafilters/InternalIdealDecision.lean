module

public import Idempotent_Ultrafilters.IdealExtraRecurrence
public import Idempotent_Ultrafilters.IdealReturns
public import Idempotent_Ultrafilters.ArrayTotal
public import Idempotent_Ultrafilters.ArrayRecordLogic
public import Idempotent_Ultrafilters.UniverseArrays

/-! # Simultaneous ground-model decisions for array tests

Masks are represented by sets of natural numbers. We remove zero from
the reservoir so that changing the unused digit of a mask has no effect
on a decision over that reservoir.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set Binary
open scoped Classical

variable {M : Set V} {J : Mixed.Family} {A B C D : Set ℕ}

def Accept (J : Mixed.Family) (C A : Set ℕ) : Prop := (high ⁻¹' C) \ A ∈ J

def Decided (J : Mixed.Family) (C A : Set ℕ) : Prop := Accept J C A ∨ (high ⁻¹' C) ∩ A ∈ J

def sign (A : Set ℕ) (e : Prop) := {n | n ∈ A ↔ e}

theorem sign_true {e : Prop} (he : e) (A : Set ℕ) : sign A e = A := by
  ext n
  simp [sign,he]

theorem sign_false {e : Prop} (he : ¬ e) (A : Set ℕ) : sign A e = Aᶜ := by
  ext n
  simp [sign,he]

theorem accept_def (h : TransitiveZF M) (mj : family J ∈ M)
    {k : ℕ} {a c : Env k → Set ℕ} (mc : RealTerm M c) (ma : RealTerm M a) :
    Definable M fun v => Accept J (c v) (a v) :=
  ((diffReal h (preimage_term h (high_mem h) mc) ma).mem
    (Term.param mj)).congr fun _ _ => mem_family

theorem sign_term (h : TransitiveZF M) {k : ℕ} {a : Env k → Set ℕ} {e : Env k → Prop}
    (ma : RealTerm M a) (de : Definable M e) :
    RealTerm M fun v => sign (a v) (e v) := by
  apply realAbstraction h
  exact (FilterTest.digit ((first M k).num h) ma.weaken).iff (de.reindex Fin.succ)

theorem sign_mem (h : TransitiveZF M) (ma : A ∈ reals M) (e : Prop) :
    sign A e ∈ reals M := by
  by_cases he : e
  · rwa [sign_true he]
  rw [sign_false he]
  exact compl_mem_reals h ma

theorem accept_sep (h : TransitiveZF M) (hj : EndpointIdeal M J)
    (mc : C ∈ reals M) (md : D ∈ reals M) (a : Accept J C A) (b : Accept J D Aᶜ) :
    (C ∩ D).Finite := by
  have m := inter_mem_reals h mc md
  apply (hj.finite _ m).mp
  apply hj.downward _ (preimage_real h (high_mem h) m) _ (hj.union _ a _ b)
  intro i hi
  by_cases e : i ∈ A
  · exact Or.inr ⟨hi.2,fun he => he e⟩
  exact Or.inl ⟨hi.1,e⟩

theorem Accept.restrict (a : Accept J C A) (h : TransitiveZF M) (hj : EndpointIdeal M J)
    (ma : A ∈ reals M) (md : D ∈ reals M) (sub : D ⊆ C) : Accept J D A :=
  hj.downward _ (diff_real h (preimage_real h (high_mem h) md) ma) _ a
    (fun _ e => ⟨sub e.1,e.2⟩)

theorem Accept.inter (a : Accept J C A) (b : Accept J C B) (hj : EndpointIdeal M J) :
    Accept J C (A ∩ B) := by
  rw [Accept,sdiff_inter]
  exact hj.union _ a _ b

theorem Accept.enlarge (a : Accept J C A) (h : TransitiveZF M) (hj : EndpointIdeal M J)
    (mc : C ∈ reals M) (mb : B ∈ reals M) (sub : A ⊆ B) : Accept J C B :=
  hj.downward _ (diff_real h (preimage_real h (high_mem h) mc) mb) _ a
    (sdiff_subset_sdiff_right sub)

theorem accept_mask (nc : 0 ∉ C) (e : mask A = mask B) : Accept J C A ↔ Accept J C B := by
  have eq : (high ⁻¹' C) \ A = (high ⁻¹' C) \ B := by
    ext i
    apply and_congr_right
    intro hi
    have ne : i ≠ 0 := by
      rintro rfl
      exact nc (by simpa [high] using hi)
    exact not_congr (mask_eq.mp e i ne)
  rw [Accept,eq]
  rfl

theorem Decided.sign (d : Decided J C A) : Accept J C (sign A (Accept J C A)) := by
  by_cases e : Accept J C A
  · rwa [sign_true e]
  rw [sign_false e,Accept,sdiff_eq,compl_compl]
  exact d.resolve_left e

theorem decide_menu (h : TransitiveZF M) (hc : DependentChoice M) (hj : EndpointIdeal M J)
    {f : ℕ → Set ℕ} (mf : omegaGraph (fun i => real (f i)) ∈ M)
    (ma : A ∈ reals M) (ai : A.Infinite) :
    ∃ C ∈ reals M, C ⊆ A ∧ C.Infinite ∧ 0 ∉ C ∧ ∀ i, Decided J C (f i) := by
  have df : Definable M (fun v : Env 2 => Decided J (asReal (v 1)) (f (num (v 0)))) := by
    have c := (Term.var M (1 : Fin 2)).toReal h
    have t := omegaReal h mf ((first M 1).num h)
    exact (accept_def h hj.internal c t).or
      (((interReal h (preimage_term h (high_mem h) c) t).mem
        (Term.param hj.internal)).congr fun _ _ => mem_family)
  have row (n) : f n ∈ reals M := pair_value_mem h mf (pair_mem_omegaGraph.mpr rfl)
  obtain ⟨s,ms,s0,si,sd,sp⟩ := fusion h hc (P := fun i C => Decided J C (f i)) df
    (fun i _ mb => hj.decide h (row i) mb) ma ai
  obtain ⟨D,md,di,ds⟩ := diagonal h ms si sd
  let C := (D ∩ A) \ {0}
  have mc : C ∈ reals M := diff_real h (inter_mem_reals h md ma)
    (Two.finite_real h (finite_singleton 0))
  have da := ds 0
  rw [s0] at da
  have ci : C.Infinite := by
    apply (di.sdiff (da.union (finite_singleton 0))).mono
    rintro n ⟨hn,hn'⟩
    exact ⟨⟨hn,by_contra fun e => hn' (.inl ⟨hn,e⟩)⟩,fun e => hn' (.inr e)⟩
  refine ⟨C,mc,fun _ e => e.1.2,ci,fun e => e.2 rfl,fun i => ?_⟩
  have m : s (i+1) ∈ reals M := pair_value_mem h ms (pair_mem_omegaGraph.mpr rfl)
  exact hj.decide_mono h (row i) m mc ((ds _).subset fun _ e => ⟨e.1.1.1,e.2⟩) (sp i)

end Idempotent_Ultrafilters.Universe.Arrays
