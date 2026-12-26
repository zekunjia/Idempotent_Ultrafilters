module

public import Idempotent_Ultrafilters.GalvinBad

/-! # A finite-pattern dichotomy internal to a transitive model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Galvin
open Set

variable {F : Mixed.Family} {s Y A B : Set ℕ}

private def Avoid (M : Set V) (F : Mixed.Family) (Y s B : Set ℕ) :=
  s ⊆ Y → Reject M F s (rest Y s) → ∀ j ∈ B, j ∉ bad M F Y s

private theorem avoid_def (h : TransitiveZF M) (hf : family F ∈ M)
    (hy : Y ∈ reals M) {k : ℕ} {a b : Env k → Set ℕ}
    (ha : RealTerm M a) (hb : RealTerm M b) :
    Definable M (fun v => Avoid M F Y (a v) (b v)) := by
  have y : RealTerm M (fun _ : Env k => Y) := Term.param hy
  apply (subsetReal h ha y).imp
  apply (reject_def h hf ha (rest_term h y ha)).imp
  apply allNat h
  have j := (first M k).num h
  exact (FilterTest.digit j hb.weaken).imp
    (FilterTest.digit j (bad_term h hf y ha).weaken).neg

private theorem avoid_dense (h : TransitiveZF M) (hf : family F ∈ M)
    (hy : Y ∈ reals M) (hu : Uniform M F Y) (hs : s.Finite)
    (hb : B ∈ reals M) (bi : B.Infinite) :
    ∃ C ∈ reals M, C ⊆ B ∧ C.Infinite ∧ Avoid M F Y s C := by
  by_cases he : s ⊆ Y
  · by_cases hr : Reject M F s (rest Y s)
    · have e := bad_finite h hf hy hu hs he hr
      exact ⟨_,diff_real h hb (Two.finite_real h e),sdiff_subset,bi.sdiff e,
        fun _ _ _ hj => hj.2⟩
    · exact ⟨_,hb,Subset.rfl,bi,fun _ r => (hr r).elim⟩
  · exact ⟨_,hb,Subset.rfl,bi,fun e => (he e).elim⟩

theorem thin (h : TransitiveZF M) (hc : DependentChoice M) (hf : family F ∈ M)
    (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ Y ∈ reals M, Y ⊆ A ∧ Y.Infinite ∧
      ((∀ s : Set ℕ, s.Finite → s ⊆ Y → s ∉ F) ∨ Accept M F ∅ Y) := by
  obtain ⟨Y,hy,ys,yi,hu⟩ := uniformize h hc hf ha hi
  rcases hu.decide finite_empty (empty_subset Y) with acc | rej
  · exact ⟨Y,hy,ys,yi,Or.inr (acc.restrict fun _ hj => ⟨hj,by simp⟩)⟩
  obtain ⟨Z,hz,zs,zi,hfuse⟩ := stem_fusion h hc (Avoid M F Y)
    (fun x y => avoid_def h hf hy x y)
    (fun _ _ _ _ _ _ r _ _ cb _ e hr j hj => r e hr j (cb hj))
    (fun _ _ fs _ b i => avoid_dense h hf hy hu fs b i) hy yi
  refine ⟨Z,hz,zs.trans ys,zi,Or.inl ?_⟩
  have all : ∀ n : ℕ, ∀ t : Set ℕ, t ⊆ Z → t ⊆ Iio n → Reject M F t (rest Y t) := by
    intro n
    induction n with
    | zero =>
      intro t _ te
      have eq : t = ∅ := eq_empty_of_forall_notMem fun _ hj => Nat.not_lt_zero _ (te hj)
      exact eq.symm ▸ rej
    | succ n ih =>
      intro t ts te
      by_cases hn : n ∈ t
      · let u := t \ {n}
        have us : u ⊆ Z := sdiff_subset.trans ts
        have ue : u ⊆ Iio n := by
          intro j hj
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (te hj.1)) hj.2
        obtain ⟨B,_,_,hb,ha⟩ := hfuse u ((finite_Iio n).subset ue) us
        have e : insert n u = t := insert_sdiff_self_of_mem hn
        have nb := hb (us.trans zs) (ih u us ue) n (ha n (ts hn) fun _ hj => ue hj)
        have rh : Reject M F (insert n u) (rest Y (insert n u)) :=
          of_not_not fun hnr => nb ⟨⟨zs (ts hn),fun _ hj => ue hj⟩,hnr⟩
        rwa [e] at rh
      · exact ih t ts fun _ hj => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (te hj))
          (fun e => hn (e ▸ hj))
  intro t tf ts ht
  obtain ⟨n,hn⟩ := tf.bddAbove
  apply all (n+1) t ts (fun _ hj => Nat.lt_succ_of_le (hn hj)) _
    (rest_mem h hy tf) Subset.rfl (rest_inf yi tf)
  intro E _ _ _
  exact ⟨0,by simpa using ht⟩

end Galvin

end Idempotent_Ultrafilters.Universe
