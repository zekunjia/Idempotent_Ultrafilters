module

public import Idempotent_Ultrafilters.RelAnalyticTree
public import Idempotent_Ultrafilters.UniverseFusion
public import Idempotent_Ultrafilters.UniverseTwoStep

/-!
# Representing an internal closed relation by its tree of prefixes

Take all finite prefixes of internal triples satisfying the relation.
An internal branch through this tree is approximated to every length by
such triples, so prefix closure places the branch itself in the relation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Analytic

open ForcingName Set

variable {M : Set V} {P : Predicate}

/-- A common internal bound for all finite nodes, even of external triples. -/
private theorem bound_nodes (h : TransitiveZF M) :
    ∃ D ∈ M, ∀ X Y z n, node X Y z n ∈ D := by
  have w := reals_mem h
  obtain ⟨B,hb,eb⟩ := Fusion.bound h w w
  obtain ⟨C,hc,ec⟩ := Fusion.bound h w hb
  obtain ⟨D,hd,ed⟩ := Fusion.bound h h.infinity hc
  refine ⟨D,hd,fun X Y z n => ed _ (nat_mem_omega n) _ (ec _ ?_ _ (eb _ ?_ _ ?_))⟩
  · exact mem_family.mpr (Two.finite_real h ((finite_Iio n).subset inter_subset_right))
  · exact mem_family.mpr (Two.finite_real h ((finite_Iio n).subset inter_subset_right))
  · apply mem_family.mpr
    apply Two.finite_real h
    exact (finite_Iio n).image (fun i => Bases.cell i (z i))

theorem node_agree {X Y B C : Set ℕ} {z w : ℕ → ℕ} {m n : ℕ}
    (e : node B C w m = node X Y z n) :
    ∀ i < n, (i ∈ B ↔ i ∈ X) ∧ (i ∈ C ↔ i ∈ Y) ∧ w i = z i := by
  simp only [node,ZFSet.pair_inj,nat_inj.eq_iff,real_inj.eq_iff] at e
  obtain ⟨rfl,hx,hy,hz⟩ := e
  intro i hi
  have a := Set.ext_iff.mp hx i
  have b := Set.ext_iff.mp hy i
  have c := (Set.ext_iff.mp hz (Bases.cell i (w i))).mp ⟨i,hi,rfl⟩
  obtain ⟨j,_,e⟩ := c
  obtain ⟨rfl,ew⟩ := Bases.cell_injective e
  exact ⟨by simpa only [mem_inter_iff,mem_Iio,and_iff_left hi] using a,
    by simpa only [mem_inter_iff,mem_Iio,and_iff_left hi] using b,ew.symm⟩

private def Occurs (M : Set V) (P : Predicate) (t : V) :=
  ∃ X ∈ reals M, ∃ Y ∈ reals M, ∃ g ∈ reals M,
    (∃ z, codeGraph z = g ∧ P X Y z) ∧ ∃ n, node X Y (Recovery.decode g) n = t

private theorem occurs_def (h : TransitiveZF M) (hd : Internal M P) :
    Definable M fun v : Env 1 => Occurs M P (v 0) := by
  unfold Occurs
  apply exReal h
  apply exReal h
  apply exReal h
  have x := ((first M 1).toReal h).weaken.weaken
  have y := ((first M 2).toReal h).weaken
  have g := (first M 3).toReal h
  apply (hd x y g).and
  apply exNat h
  exact (node_term h x.weaken y.weaken g.weaken ((first M 4).num h)).eq
    (Term.var M (4 : Fin 5))

theorem represent (h : TransitiveZF M) (hd : Internal M P) (hp : PrefixClosed M P) :
    ∃ c ∈ M, ∀ X ∈ reals M, ∀ Y ∈ reals M, ∀ z : ℕ → ℕ, MapCode M z →
      (Branches c X Y z ↔ P X Y z) := by
  obtain ⟨D,hD,bd⟩ := bound_nodes h
  obtain ⟨c,hc,ec⟩ := (occurs_def h hd).separate h hD
  refine ⟨c,hc,fun X hx Y hy z hz => ⟨fun br => hp X hx Y hy z hz ?_,?_⟩⟩
  · intro n
    obtain ⟨B,hb,C,hc',_,hg,⟨w,rfl,hw⟩,m,eq⟩ := ((ec _).mp (br n)).2
    rw [Recovery.leftInverse] at eq
    exact ⟨B,hb,C,hc',w,(graph_iff h).mpr hg,hw,node_agree eq⟩
  · intro e n
    exact (ec _).mpr ⟨bd X Y z n,X,hx,Y,hy,_,numeric_real h hz,⟨z,rfl,e⟩,
      n,by rw [Recovery.leftInverse]⟩

end Idempotent_Ultrafilters.Universe.Rel.Analytic
