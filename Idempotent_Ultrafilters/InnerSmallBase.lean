module

public import Idempotent_Ultrafilters.RealOrdinalHull
public import Idempotent_Ultrafilters.UniverseWellOrder
public import Idempotent_Ultrafilters.SmallOrdinal

/-!
# Small subsets in inner models with the same reals

For a subset of an enumerable set, keep the numerical indices of its
members. For an enumerable family of such subsets, keep instead a
single real coding the incidence matrix of the two enumerations.
Neither enumeration is required to be injective or to have exact range.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N W : Set V} {A B : V}

theorem SmallSet.subset (hs : SmallSet M A) (he : B ⊆ A) : SmallSet M B := by
  obtain ⟨f,hf,hu,ht⟩ := hs
  exact ⟨f,hf,hu,fun b hb => ht b (he hb)⟩

theorem SmallSet.by_term (h : TransitiveZF M) {f : ℕ → V}
    (ht : Term M (fun v : Env 1 => f (num (v 0)))) (he : ∀ x ∈ A, ∃ i, f i = x) :
    SmallSet M A := by
  obtain ⟨g,hg,eg⟩ := ht.graph_mem h h.infinity
  refine ⟨g,hg,?_,?_⟩
  · intro x y z hy hz
    obtain ⟨u,_,eu⟩ := (eg _).mp hy
    obtain ⟨v,_,ev⟩ := (eg _).mp hz
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eu
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp ev
    rfl
  · intro x hx
    obtain ⟨i,rfl⟩ := he x hx
    exact ⟨i,(eg _).mpr ⟨_,nat_mem_omega i,by simp⟩⟩

theorem subset_down (h : TransitiveZF W) (hn : TransitiveZF N)
    (incl : N ⊆ W) (same : reals N = reals W) (ha : A ∈ N)
    (hs : SmallSet N A) (hb : B ∈ W) (he : B ⊆ A) : B ∈ N := by
  obtain ⟨f,hf,hu,ht⟩ := hs
  let E := {i : ℕ | applyGraph f (nat i) ∈ B}
  have hE : E ∈ reals N := by
    rw [same]
    have t := (Term.param (incl hf)).app ((first W 0).num h) h (fun _ _ => hu)
    exact (realAbstraction h (fun _ : Env 0 => fun i => applyGraph f (nat i) ∈ B)
      (t.mem (Term.param hb))).closed Fin.elim0 (fun i => Fin.elim0 i)
  have test : Definable N (fun v : Env 1 => ∃ i ∈ E, applyGraph f (nat i) = v 0) := by
    apply exNat hn
    have i := (first N 1).num hn
    have e : RealTerm N (fun _ : Env 2 => E) := Term.param hE
    exact (FilterTest.digit i e).and
      (((Term.param hf).app i hn (fun _ _ => hu)).eq (first N 0).weaken)
  obtain ⟨C,hC,eC⟩ := test.separate hn ha
  have eq : C = B := by
    apply ZFSet.ext
    intro x
    rw [eC]
    constructor
    · rintro ⟨_,i,hi,rfl⟩
      exact hi
    · intro hx
      obtain ⟨i,hi⟩ := ht x (he hx)
      exact ⟨he hx,i,show applyGraph f (nat i) ∈ B by rwa [hu.apply_eq hi],hu.apply_eq hi⟩
  exact eq ▸ hC

namespace Incidence

noncomputable def row (A f : V) (E : Set ℕ) (j : ℕ) :=
  ZFSet.sep (fun x => ∃ i, Bases.cell i j ∈ E ∧ applyGraph f (nat i) = x) A

theorem row_term (h : TransitiveZF M) (ha : A ∈ M) {f : V} (hf : f ∈ M) (hu : Functional f)
    {E : Set ℕ} (he : E ∈ reals M) :
    Term M (fun v : Env 1 => row A f E (num (v 0))) := by
  unfold row
  apply WellOrdering.restrictTerm h ha
  apply exNat h
  have i := (first M 2).num h
  have j := ((first M 0).num h).lift.lift
  have t : RealTerm M (fun _ : Env 3 => E) := Term.param he
  exact (FilterTest.digit (numbered h i j) t).and
    (((Term.param hf).app i h (fun _ _ => hu)).eq (first M 1).weaken)

theorem matrix (h : TransitiveZF M) {f g : V} (hf : f ∈ M) (hu : Functional f)
    (hg : g ∈ M) (hv : Functional g) :
    ∃ E ∈ reals M, ∀ i j, Bases.cell i j ∈ E ↔ applyGraph f (nat i) ∈ applyGraph g (nat j) := by
  let E := {n | ∃ i j, Bases.cell i j = n ∧ applyGraph f (nat i) ∈ applyGraph g (nat j)}
  have test : Definable M (fun v : Env 1 => num (v 0) ∈ E) := by
    change Definable M (fun v : Env 1 =>
      ∃ i j, Bases.cell i j = num (v 0) ∧ applyGraph f (nat i) ∈ applyGraph g (nat j))
    apply exNat h
    apply exNat h
    have i := ((first M 1).num h).lift
    have j := (first M 2).num h
    have n := ((first M 0).num h).lift.lift
    exact (((numbered h i j).eq n).congr fun _ _ => nat_inj.eq_iff).and
      (((Term.param hf).app i h (fun _ _ => hu)).mem ((Term.param hg).app j h (fun _ _ => hv)))
  refine ⟨E,(realAbstraction h (fun _ : Env 0 => fun i => i ∈ E) test).closed
    Fin.elim0 (fun i => Fin.elim0 i),?_⟩
  intro i j
  constructor
  · rintro ⟨a,b,e,he⟩
    obtain ⟨rfl,rfl⟩ := Bases.cell_injective e
    exact he
  · exact fun e => ⟨i,j,rfl,e⟩

end Incidence

theorem subsets_down (h : TransitiveZF W) (hn : TransitiveZF N)
    (incl : N ⊆ W) (same : reals N = reals W) (ha : A ∈ N)
    (hs : SmallSet N A) (hb : B ∈ W) (he : ∀ b ∈ B, b ⊆ A) (hB : SmallSet W B) :
    B ∈ N ∧ SmallSet N B := by
  obtain ⟨f,hf,hu,ht⟩ := hs
  obtain ⟨g,hg,hv,hr⟩ := hB
  obtain ⟨E,he',eE⟩ := Incidence.matrix h (incl hf) hu hg hv
  rw [← same] at he'
  have tf := Incidence.row_term hn ha hf hu he'
  obtain ⟨C,hC,eC⟩ := tf.image hn hn.infinity
  have hc : SmallSet N C := by
    apply SmallSet.by_term hn (f := Incidence.row A f E) tf
    intro y hy
    obtain ⟨x,_,e⟩ := (eC y).mp hy
    exact ⟨num x,e⟩
  have sub : B ⊆ C := by
    intro b hb'
    obtain ⟨j,hj⟩ := hr b hb'
    apply (eC _).mpr
    refine ⟨_,nat_mem_omega j,?_⟩
    change Incidence.row A f E (num (nat j)) = b
    rw [num_nat]
    apply ZFSet.ext
    intro x
    rw [Incidence.row,ZFSet.mem_sep]
    constructor
    · rintro ⟨_,i,hi,rfl⟩
      rwa [← hv.apply_eq hj,← eE]
    · intro hx
      obtain ⟨i,hi⟩ := ht x (he b hb' hx)
      exact ⟨he b hb' hx,i,(eE _ _).mpr (by rwa [hu.apply_eq hi,hv.apply_eq hj]),hu.apply_eq hi⟩
  exact ⟨subset_down h hn incl same hC hc hb sub,hc.subset sub⟩

end Idempotent_Ultrafilters.Universe
