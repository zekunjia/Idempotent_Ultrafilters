module

public import Idempotent_Ultrafilters.RamseyDomain
public import Idempotent_Ultrafilters.UniverseTwoStep
public import Idempotent_Ultrafilters.RawGeneric

/-!
# Mathias conditions over a transitive ground

A condition is a finite stem followed by an infinite reservoir belonging
to the ground. Codes retain both components, including the stem.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mathias

open ForcingName Set

variable {M : Set V} {k : ℕ}

structure Condition (M : Set V) where
  s : Set ℕ
  fin : s.Finite
  A : Set ℕ
  mem : A ∈ reals M
  inf : A.Infinite
  lt : ∀ i ∈ s, ∀ j ∈ A, i < j

instance : Preorder (Condition M) where
  le q p := p.s ⊆ q.s ∧ q.s ⊆ p.s ∪ p.A ∧ q.A ⊆ p.A
  le_refl _ := ⟨Subset.rfl,subset_union_left,Subset.rfl⟩
  le_trans _ _ _ hq hp :=
    ⟨hp.1.trans hq.1,hq.2.1.trans (union_subset hp.2.1 (hp.2.2.trans subset_union_right)),
      hq.2.2.trans hp.2.2⟩

theorem le_iff (q p : Condition M) :
    q ≤ p ↔ p.s ⊆ q.s ∧ q.s ⊆ p.s ∪ p.A ∧ q.A ⊆ p.A := Iff.rfl

def Valid (s A : Set ℕ) := s.Finite ∧ A.Infinite ∧ ∀ i ∈ s, ∀ j ∈ A, i < j

theorem valid_def (h : TransitiveZF M) {s A : Env k → Set ℕ} (hs : RealTerm M s)
    (ha : RealTerm M A) : Definable M fun v => Valid (s v) (A v) := by
  unfold Valid
  refine ((infinite_def h hs).neg.congr fun _ _ => not_not).and ((infinite_def h ha).and ?_)
  apply allNat h
  have i := (first M k).num h
  refine (FilterTest.digit i hs.weaken).imp ?_
  apply allNat h
  have j := (first M (k+1)).num h
  exact (FilterTest.digit j ha.weaken.weaken).imp ((i.lift.mem j).congr fun _ _ => nat_mem)

noncomputable def code (p : Condition M) := ZFSet.pair (real p.s) (real p.A)

theorem carrier (h : TransitiveZF M) : ∃ C ∈ M, ∀ z, z ∈ C ↔ ∃ p : Condition M, code p = z := by
  obtain ⟨C,hc,ec⟩ := relation_set h (reals_mem h) (reals_mem h)
    (R := fun x y => Valid (asReal x) (asReal y))
    (valid_def h ((first M 1).toReal h) ((first M 0).toReal h).weaken)
  refine ⟨C,hc,?_⟩
  intro z
  rw [ec]
  constructor
  · rintro ⟨x,hx,y,hy,hv,e⟩
    obtain ⟨s,hs,rfl⟩ := mem_family_iff.mp hx
    obtain ⟨A,ha,rfl⟩ := mem_family_iff.mp hy
    rw [asReal_real,asReal_real] at hv
    exact ⟨⟨s,hv.1,A,ha,hv.2.1,hv.2.2⟩,e⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,mem_family.mpr (Two.finite_real h p.fin),_,mem_family.mpr p.mem,
      by rw [asReal_real,asReal_real]; exact ⟨p.fin,p.inf,p.lt⟩,rfl⟩

def Refines (M : Set V) (x y : V) :=
  ∃ t ∈ reals M, ∃ B ∈ reals M, ∃ s ∈ reals M, ∃ A ∈ reals M,
    ZFSet.pair (real t) (real B) = x ∧ ZFSet.pair (real s) (real A) = y ∧
      s ⊆ t ∧ t ⊆ s ∪ A ∧ B ⊆ A

theorem refines_def (h : TransitiveZF M) {x y : Env k → V} (hx : Term M x) (hy : Term M y) :
    Definable M fun v => Refines M (x v) (y v) := by
  unfold Refines
  apply exReal h
  apply exReal h
  apply exReal h
  apply exReal h
  have t := ((first M k).toReal h).weaken.weaken.weaken
  have B := ((first M (k+1)).toReal h).weaken.weaken
  have s := ((first M (k+2)).toReal h).weaken
  have A := (first M (k+3)).toReal h
  exact ((t.pair B h).eq hx.weaken.weaken.weaken.weaken).and
    (((s.pair A h).eq hy.weaken.weaken.weaken.weaken).and
      ((subsetReal h s t).and ((subsetReal h t (Ramp.join h s A)).and (subsetReal h B A))))

noncomputable def site (h : TransitiveZF M) : Site M (Condition M) where
  carrier := (carrier h).choose
  code := code
  inj := by
    rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ e
    simp only [code,ZFSet.pair_inj,real_inj.eq_iff] at e
    obtain ⟨rfl,rfl⟩ := e
    rfl
  inside := (carrier h).choose_spec.1
  elements := (carrier h).choose_spec.2
  refines := Refines M
  law q p := by
    constructor
    · rintro ⟨t,_,B,_,s,_,A,_,e,f,hr⟩
      simp only [code,ZFSet.pair_inj,real_inj.eq_iff] at e f
      obtain ⟨rfl,rfl⟩ := e
      obtain ⟨rfl,rfl⟩ := f
      exact hr
    · intro hr
      exact ⟨_,Two.finite_real h q.fin,_,q.mem,_,Two.finite_real h p.fin,_,p.mem,rfl,rfl,hr⟩
  test := refines_def h

end Idempotent_Ultrafilters.Universe.Mathias
