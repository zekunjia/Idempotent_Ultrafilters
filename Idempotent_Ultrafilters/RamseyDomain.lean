module

public import Idempotent_Ultrafilters.RawReduction
public import Idempotent_Ultrafilters.TwoInputs

/-! # Internal Ramsey and uniformization properties on infinite sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Set

/-- Only the empty-stem form is needed here. -/
def RamseyDomain (M : Set V) :=
  ∀ X : Mixed.Family, family X ∈ M → ∀ A ∈ reals M, A.Infinite →
    ∃ B ∈ reals M, B ⊆ A ∧ B.Infinite ∧
      ∀ E ∈ reals M, E ⊆ B → E.Infinite → (E ∈ X ↔ B ∈ X)

/-- Uniformization on a subcone, with a graph belonging to the model. -/
def UniformDomain (M : Set V) :=
  ∀ A ∈ reals M, A.Infinite → ∀ R ∈ M,
    (∀ D ∈ reals M, D ⊆ A → D.Infinite → ∃ E ∈ reals M, ZFSet.pair (real D) (real E) ∈ R) →
    ∃ Y ∈ reals M, Y ⊆ A ∧ Y.Infinite ∧ ∃ g ∈ M, Functional g ∧
      ∀ D ∈ reals M, D ⊆ Y → D.Infinite → ∃ E ∈ reals M,
        ZFSet.pair (real D) (real E) ∈ g ∧ ZFSet.pair (real D) (real E) ∈ R

namespace Ramp

variable {k : ℕ} {a b : Env k → Set ℕ} {i : Env k → ℕ}

theorem join (h : TransitiveZF M) (ha : RealTerm M a) (hb : RealTerm M b) :
    RealTerm M (fun v => a v ∪ b v) := by
  have z := (first M k).num h
  exact realAbstraction h (fun v n => n ∈ a v ∨ n ∈ b v)
    ((FilterTest.digit z ha.weaken).or (FilterTest.digit z hb.weaken))

def MinAt (A : Set ℕ) (n : ℕ) := n ∈ A ∧ ∀ m ∈ A, n ≤ m

theorem least (h : TransitiveZF M) (ha : RealTerm M a) (hi : Number M i) :
    Definable M (fun v => MinAt (a v) (i v)) := by
  refine (FilterTest.digit hi ha).and ?_
  apply allNat h
  have j := (first M k).num h
  exact (FilterTest.digit j ha.weaken).imp (Diagonal.le hi.lift j)

theorem minimum {A : Set ℕ} (ha : A.Infinite) : ∃ n, MinAt A n := by
  classical
  exact ⟨Nat.find ha.nonempty,Nat.find_spec ha.nonempty,fun _ hm => Nat.find_min' ha.nonempty hm⟩

def Selects (g : V) (s E : Set ℕ) :=
  ∃ n : ℕ, MinAt E n ∧ nat n ∈ applyGraph g (real (s ∪ E))

variable {g : V}

theorem selects_def (h : TransitiveZF M) (hg : g ∈ M) (hf : Functional g)
    (ha : RealTerm M a) (hb : RealTerm M b) :
    Definable M (fun v => Selects g (a v) (b v)) := by
  unfold Selects
  apply exNat h
  have j := (first M k).num h
  have t := (Term.param hg).app (join h ha hb) h (fun _ _ => hf)
  exact (least h hb.weaken j).and (j.mem t.weaken)

def Hom (M : Set V) (g : V) (s B : Set ℕ) :=
  ∀ E ∈ reals M, E ⊆ B → E.Infinite → (Selects g s E ↔ Selects g s B)

theorem hom_def (h : TransitiveZF M) (hg : g ∈ M) (hf : Functional g)
    (ha : RealTerm M a) (hb : RealTerm M b) :
    Definable M (fun v => Hom M g (a v) (b v)) := by
  unfold Hom
  apply FilterTest.forallReal h
  have e := (first M k).toReal h
  exact (subsetReal h e hb.weaken).imp ((infinite_def h e).imp
    ((selects_def h hg hf ha.weaken e).iff (selects_def h hg hf ha.weaken hb.weaken)))

variable {s B C : Set ℕ}

theorem Hom.restrict (hs : Hom M g s B) (hc : C ∈ reals M) (hi : C.Infinite) (he : C ⊆ B) :
    Hom M g s C :=
  fun E hE e i => (hs E hE (e.trans he) i).trans (hs C hc he hi).symm

theorem thin (h : TransitiveZF M) (hr : RamseyDomain M) (hg : g ∈ M)
    (hf : Functional g) (hs : s ∈ reals M) (hb : B ∈ reals M) (hi : B.Infinite) :
    ∃ C ∈ reals M, C ⊆ B ∧ C.Infinite ∧ Hom M g s C := by
  let X := {E ∈ reals M | Selects g s E}
  have hx : family X ∈ M :=
    byRule h _ (selects_def h hg hf (a := fun _ => s) (Term.param hs) ((first M 0).toReal h))
  obtain ⟨C,hc,e,i,ho⟩ := hr _ hx B hb hi
  exact ⟨C,hc,e,i,fun E hE hsub hE' =>
    (and_iff_right hE).symm.trans ((ho E hE hsub hE').trans (and_iff_right hc))⟩

theorem thin_many (h : TransitiveZF M) (hr : RamseyDomain M) (hg : g ∈ M)
    (hf : Functional g) {L : Set (Set ℕ)} (hl : L.Finite)
    (hb : B ∈ reals M) (hi : B.Infinite) :
    ∃ C ∈ reals M, C ⊆ B ∧ C.Infinite ∧ ∀ s ∈ L, s ∈ reals M → Hom M g s C := by
  classical
  induction L, hl using Finite.induction_on with
  | empty => exact ⟨B,hb,Subset.rfl,hi,by simp⟩
  | @insert s L _ _ ih =>
    obtain ⟨C,hc,e,i,ho⟩ := ih
    by_cases hs : s ∈ reals M
    · obtain ⟨D,hd,u,j,hh⟩ := thin h hr hg hf hs hc i
      refine ⟨D,hd,u.trans e,j,?_⟩
      rintro t (rfl | ht) ht'
      · exact hh
      · exact (ho t ht ht').restrict hd j u
    · refine ⟨C,hc,e,i,?_⟩
      rintro t (rfl | ht) ht'
      · exact (hs ht').elim
      · exact ho t ht ht'

end Ramp

end Idempotent_Ultrafilters.Universe
