module

public import Idempotent_Ultrafilters.RelCubeBase

/-!
# Combining a coded sequence of closed certificates

At a limit node a violation consists of a first index and a finite
obstruction to the corresponding child strictly above that index.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {C : ℕ → V} {p r : Mixed.Family} {f : ℕ → Mixed.Family}

theorem Cube.node (h : TransitiveZF M) (hc : omegaGraph C ∈ M) :
    ∃ c ∈ M, ∀ X Y, Cube c X Y ↔ ∀ i ∈ Y, Cube (C i) X (Y ∩ Ioi i) := by
  let P (s t : Set ℕ) := ∃ i ∈ t, ∃ u ∈ reals M,
    u ⊆ t ∧ (∀ j ∈ u, i < j) ∧ ZFSet.pair (real s) (real u) ∈ C i
  have hd : Definable M fun v : Env 2 => P (asReal (v 0)) (asReal (v 1)) := by
    unfold P
    apply exNat h
    have s := (first M 1).toReal h
    have t := (Term.var M (1 : Fin 2)).toReal h
    have i := (first M 2).num h
    apply (FilterTest.digit i t.weaken).and
    apply exReal h
    have u := (first M 3).toReal h
    apply (subsetReal h u t.weaken.weaken).and
    apply Definable.and _ ((Diagonal.term h hc i.lift).relation s.weaken.weaken u h)
    apply allNat h
    have j := (first M 4).num h
    exact (FilterTest.digit j u.weaken).imp
      ((i.lift.lift.mem j).congr fun _ _ => nat_mem)
  obtain ⟨c,hm,he⟩ := pair_graph h hd
  refine ⟨c,hm,fun X Y => ⟨?_,?_⟩⟩
  · intro hx i hi s u hs hu hpair ha hb
    have hsf := Two.finite_real h hs
    have htf := Two.finite_real h (hu.insert i)
    refine hx s (insert i u) hs (hu.insert i) ((he _ hsf _ htf).mpr ?_) ha
      (insert_subset hi (hb.trans inter_subset_left))
    exact ⟨i,mem_insert _ _,u,Two.finite_real h hu,subset_insert _ _,
      fun _ hj => (hb hj).2,hpair⟩
  · intro hd' s t hs ht hpair ha hb
    obtain ⟨i,hi,u,_,hsu,hlt,hu⟩ := (he _ (Two.finite_real h hs) _ (Two.finite_real h ht)).mp hpair
    exact hd' i (hb hi) s u hs (ht.subset hsu) hu ha
      (fun j hj => ⟨hb (hsu hj),hlt j hj⟩)

theorem Cube.sequence (h : TransitiveZF M) (hc : DependentChoice M)
    (wp : family p ∈ M) (hp : Mixed.FreeOn (reals M) p) (hf : Seq M f)
    (he : ∀ i, ∃ c ∈ M, ∀ X ∈ reals M, X ∈ f i ↔ ∃ Y ∈ p, Cube c X Y) :
    ∃ C : ℕ → V, omegaGraph C ∈ M ∧
      ∀ i, ∀ X ∈ reals M, X ∈ f i ↔ ∃ Y ∈ p, Cube (C i) X Y := by
  apply choose_sequence h hc (P := fun i c =>
    ∀ X ∈ reals M, X ∈ f i ↔ ∃ Y ∈ p, Cube c X Y) _ he
  apply FilterTest.forallReal h
  have x := (first M 2).toReal h
  have i := ((first M 1).num h).lift
  have c := (Term.var M (1 : Fin 2)).weaken
  apply ((x.mem (hf.term h i)).congr fun _ _ => mem_family).iff
  have hd : Definable M fun v : Env 3 =>
      ∃ Y ∈ reals M, Y ∈ p ∧ Cube (v 2) (asReal (v 0)) Y := by
    apply exReal h
    have y := (first M 3).toReal h
    exact ((y.mem (Term.param wp)).congr fun _ _ => mem_family).and
      (cube_def h c.weaken x.weaken y)
  exact hd.congr fun _ _ => ⟨fun ⟨Y,_,hy,hd'⟩ => ⟨Y,hy,hd'⟩,
    fun ⟨Y,hy,hd'⟩ => ⟨Y,hp.subset hy,hy,hd'⟩⟩

end Idempotent_Ultrafilters.Universe.Rel
