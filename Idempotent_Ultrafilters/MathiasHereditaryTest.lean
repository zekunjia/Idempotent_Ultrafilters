module

public import Idempotent_Ultrafilters.MathiasHereditaryBase

/-! # Ground tests for uniform stem witnesses and their acceptance -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mathias

open ForcingName Set

variable {M : Set V} {k : ℕ} {D : V} {a s : Env k → Set ℕ}

theorem witness_def (h : TransitiveZF M) (hd : D ∈ M) (ha : RealTerm M a)
    (hs : RealTerm M s) : Definable M fun v =>
      ∃ q : Condition M, code q ∈ D ∧ q.s = s v ∧
        ∀ j ∈ a v, (∀ i ∈ s v, i < j) → j ∈ q.A := by
  have test : Definable M fun v => ∃ B ∈ reals M, Valid (s v) B ∧
      ZFSet.pair (real (s v)) (real B) ∈ D ∧
      ∀ j ∈ a v, (∀ i ∈ s v, i < j) → j ∈ B := by
    apply exReal h
    have b := (first M k).toReal h
    apply (valid_def h hs.weaken b).and
    apply ((Term.param hd).relation hs.weaken b h).and
    apply allNat h
    have j := (first M (k+1)).num h
    apply (FilterTest.digit j ha.weaken.weaken).imp
    refine Definable.imp ?_ (FilterTest.digit j b.weaken)
    apply allNat h
    have i := (first M (k+2)).num h
    exact (FilterTest.digit i hs.weaken.weaken.weaken).imp
      ((i.mem j.lift).congr fun _ _ => nat_mem)
  apply test.congr
  intro v _
  constructor
  · rintro ⟨B,hB,hv,hq,ht⟩
    exact ⟨⟨_,hv.1,B,hB,hv.2.1,hv.2.2⟩,hq,rfl,ht⟩
  · rintro ⟨q,hq,es,ht⟩
    refine ⟨q.A,q.mem,?_,?_,ht⟩
    · rw [← es]
      exact ⟨q.fin,q.inf,q.lt⟩
    · rw [← es]
      exact hq

theorem witnesses_mem (h : TransitiveZF M) (hd : D ∈ M) {A : Set ℕ} (ha : A ∈ reals M) :
    family (witnesses M D A) ∈ M :=
  byRule h _ (witness_def h hd (a := fun _ => A) (Term.param ha) ((first M 0).toReal h))

theorem witness_mem_def (h : TransitiveZF M) (hd : D ∈ M) (ha : RealTerm M a)
    (hs : RealTerm M s) : Definable M fun v => s v ∈ witnesses M D (a v) :=
  (witness_def h hd ha hs).congr fun v hv => (and_iff_right (hs.closed v hv)).symm

private theorem cut (h : TransitiveZF M) (ha : RealTerm M a) {n : Env k → ℕ}
    (hn : Number M n) : RealTerm M fun v => a v ∩ Iio (n v) := by
  have i := (first M k).num h
  exact realAbstraction h (fun v j => j ∈ a v ∧ j < n v)
    ((FilterTest.digit i ha.weaken).and ((i.mem hn.lift).congr fun _ _ => nat_mem))

theorem accept_def (h : TransitiveZF M) (hd : D ∈ M) (ha : RealTerm M a) (hs : RealTerm M s) :
    Definable M fun v => Galvin.Accept M (witnesses M D (a v)) (s v) (a v) := by
  unfold Galvin.Accept
  apply FilterTest.forallReal h
  have e := (first M k).toReal h
  apply (subsetReal h e ha.weaken).imp
  apply (infinite_def h e).imp
  apply exNat h
  have n := (first M (k+1)).num h
  exact witness_mem_def h hd ha.weaken.weaken
    (Ramp.join h hs.weaken.weaken (cut h e.weaken n))

theorem sweep_set (h : TransitiveZF M) (hd : D ∈ M) :
    ∃ T ∈ M, ∀ p : Condition M, code p ∈ T ↔ StrongSweep M D p := by
  let R (x y : V) := ∀ t ∈ reals M, t ⊆ asReal x →
    Galvin.Accept M (witnesses M D (asReal y)) t (asReal y)
  have test : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    unfold R
    apply FilterTest.forallReal h
    have t := (first M 2).toReal h
    have s := ((first M 1).toReal h).weaken
    have a := ((first M 0).toReal h).weaken.weaken
    exact (subsetReal h t s).imp (accept_def h hd a t)
  obtain ⟨T,ht,et⟩ := relation_set h (reals_mem h) (reals_mem h) (R := R) test
  refine ⟨T,ht,?_⟩
  intro p
  rw [et]
  constructor
  · rintro ⟨x,_,y,_,hr,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    simp only [R,asReal_real] at hr
    exact fun t ht => hr t (Two.finite_real h (p.fin.subset ht)) ht
  · intro hs
    refine ⟨_,mem_family.mpr (Two.finite_real h p.fin),_,mem_family.mpr p.mem,?_,rfl⟩
    simp only [R,asReal_real]
    exact fun t _ ht => hs t ht

end Idempotent_Ultrafilters.Universe.Mathias
