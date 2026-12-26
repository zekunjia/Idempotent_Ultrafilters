module

public import Idempotent_Ultrafilters.CompareBranches
public import Idempotent_Ultrafilters.RawGather

/-! # Reflection for a definable graph with labelled vertices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

theorem BranchReflection.of_relation {M : Set V} {w : Mixed.Family} {D : Set ℕ}
    (r : BranchReflection M w D) (h : TransitiveZF M) {U : V} (hu : U ∈ M)
    {R : V → V → Prop} {C B : V → ℕ → Prop}
    (hr : Definable M fun v : Env 2 => R (v 0) (v 1))
    (hc : ∀ {k : ℕ} {a : Env k → V} {n : Env k → ℕ}, Term M a → Number M n →
      Definable M fun v => C (a v) (n v))
    (hb : ∀ {k : ℕ} {a : Env k → V} {n : Env k → ℕ}, Term M a → Number M n →
      Definable M fun v => B (a v) (n v))
    {X : Set ℕ} (sx : X ⊆ D) (xi : X.Infinite) {f : ℕ → V}
    (hf : ∀ n, f n ∈ U ∧ (∀ i, C (f n) i → (i ∈ X ↔ B (f n) i)) ∧ R (f n) (f (n+1))) :
    ∃ Y ∈ w, ∃ g, omegaGraph g ∈ M ∧
      ∀ n, g n ∈ U ∧ (∀ i, C (g n) i → (i ∈ Y ↔ B (g n) i)) ∧ R (g n) (g (n+1)) := by
  have table (P : V → ℕ → Prop) (d : Definable M fun v : Env 2 => P (v 0) (num (v 1))) :
      ∃ T ∈ M, ∀ x ∈ U, ∀ i, ZFSet.pair x (nat i) ∈ T ↔ P x i := by
    obtain ⟨T,ht,et⟩ := relation_set h hu h.infinity (R := fun x y => P x (num y)) d
    refine ⟨T,ht,fun x hx i => ?_⟩
    rw [et]
    constructor
    · rintro ⟨a,_,b,_,p,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      rwa [num_nat] at p
    · exact fun p => ⟨_,hx,_,nat_mem_omega i,by rwa [num_nat],rfl⟩
  have n := ((Term.var M (1 : Fin 2)).num h)
  obtain ⟨c,mc,ec⟩ := table C (hc (first M 1) n)
  obtain ⟨b,mb,eb⟩ := table B (hb (first M 1) n)
  obtain ⟨L,ml,el⟩ := relation_set h hu hu hr
  have tr : Traces U L c b X f := fun j => ⟨(hf j).1,fun i ci =>
    ((hf j).2.1 i ((ec _ (hf j).1 i).mp ci)).trans (eb _ (hf j).1 i).symm,
    (el _).mpr ⟨_,(hf j).1,_,(hf (j+1)).1,(hf j).2.2,rfl⟩⟩
  obtain ⟨Y,hy,g,mg,hg⟩ := r _ hu _ ml _ mc _ mb X sx xi ⟨f,tr⟩
  refine ⟨Y,hy,g,mg,fun j => ⟨(hg j).1,fun i ci =>
    ((hg j).2.1 i ((ec _ (hg j).1 i).mpr ci)).trans (eb _ (hg j).1 i),?_⟩⟩
  obtain ⟨u,_,v,_,e,p⟩ := (el _).mp (hg j).2.2
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp p
  exact e

end Idempotent_Ultrafilters.Universe
