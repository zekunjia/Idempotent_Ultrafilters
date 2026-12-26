module

public import Idempotent_Ultrafilters.RelCubeNode

/-!
# Internal closed certificates for all computed monotone tests

Both levels of selection in the induction are internal: first one code
per child, then a support in the selective family for each accepting row.
The diagonal set is obtained from the resulting internal array.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r : Mixed.Family} {f : ℕ → Mixed.Family} {C : ℕ → V}

private theorem support_rows (h : TransitiveZF M) (hc : DependentChoice M)
    (hp : Mixed.FreeOn (reals M) p) (wp : family p ∈ M) (hf : Seq M f)
    (hC : omegaGraph C ∈ M) {X : Set ℕ} (hx : X ∈ reals M)
    (he : ∀ i, X ∈ f i → ∃ Y ∈ p, Cube (C i) X Y) :
    ∃ U : ℕ → Set ℕ, omegaGraph (fun i => real (U i)) ∈ M ∧
      (∀ i, U i ∈ p) ∧ ∀ i, X ∈ f i → Cube (C i) X (U i) := by
  have d : Definable M fun v : Env 2 => asReal (v 1) ∈ p ∧
      (X ∈ f (num (v 0)) → Cube (C (num (v 0))) X (asReal (v 1))) := by
    have i := (first M 1).num h
    have x : RealTerm M (fun _ : Env 2 => X) := Term.param hx
    have y := (Term.var M (1 : Fin 2)).toReal h
    exact ((y.mem (Term.param wp)).congr fun _ _ => mem_family).and
      (((x.mem (hf.term h i)).congr fun _ _ => mem_family).imp
        (cube_def h (Diagonal.term h hC i) x y))
  obtain ⟨U,hU,he'⟩ := choose_rows h hc
    (P := fun i Y => Y ∈ p ∧ (X ∈ f i → Cube (C i) X Y)) d (by
      intro i
      by_cases e : X ∈ f i
      · obtain ⟨Y,hy,hy'⟩ := he i e
        exact ⟨Y,hp.subset hy,hy,fun _ => hy'⟩
      · exact ⟨univ,hp.subset hp.univ,hp.univ,fun hi => (e hi).elim⟩)
  exact ⟨U,hU,fun i => (he' i).1,fun i => (he' i).2⟩

theorem Computed.cube (hg : Computed M p r) (h : TransitiveZF M)
    (hc : InternalChoice M) (hp : SelectiveOn M p) (wp : family p ∈ M) :
    ∃ c ∈ M, ∀ X ∈ reals M, X ∈ r ↔ ∃ Y ∈ p, Cube c X Y := by
  induction hg with
  | leaf hr ht hm =>
    obtain ⟨c,hc',he⟩ := Cube.leaf h hr ht hm
    exact ⟨c,hc',fun X hx =>
      ⟨fun e => ⟨_,hp.1.univ,(he X hx _).mpr e⟩,
        fun ⟨_,_,e⟩ => (he X hx _).mp e⟩⟩
  | @node r f _ hf e _ ih =>
    have dc := hc.dependentChoice h
    obtain ⟨C,hC,ec⟩ := Cube.sequence h dc wp hp.1 hf ih
    obtain ⟨c,hc',he⟩ := Cube.node h hC
    refine ⟨c,hc',fun X hx => ?_⟩
    rw [e X hx]
    constructor
    · intro hr
      obtain ⟨U,hU,hu,hu'⟩ :=
        support_rows h dc hp.1 wp hf hC hx (fun i => (ec i X hx).mp)
      obtain ⟨K,hk,hd⟩ := Pure.diagonal h hp hU hu
      refine ⟨_,hp.1.inter hk hr,(he _ _).mpr fun i hi => ?_⟩
      exact (hu' i hi.2).mono Subset.rfl (fun j hj => hd i hi.1 j hj.1.1 hj.2)
    · rintro ⟨Y,hy,hy'⟩
      exact hp.1.upward hy (hf.test_mem h hx) (fun i hi =>
        (ec i X hx).mpr ⟨_,hp.1.inter hy (Pure.tail h hp.1 i),(he _ _).mp hy' i hi⟩)

end Idempotent_Ultrafilters.Universe.Rel
