module

public import Idempotent_Ultrafilters.OrdinalRealNames
public import Idempotent_Ultrafilters.FragmentStep

/-! # Defining the same ground class map in larger models -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName RelativeL

variable {M N W S : Set V} {k : ℕ} {x : Env k → V}

theorem RelativeL.overReals_eq (eq : reals W = reals M)
    (ord : ∀ a : V, a.IsOrdinal → (a ∈ W ↔ a ∈ M)) :
    overReals W = overReals M := by
  unfold overReals
  rw [eq]
  ext z
  exact ⟨fun ⟨a,m,o,d⟩ => ⟨a,(ord a o).mp m,o,d⟩,
    fun ⟨a,m,o,d⟩ => ⟨a,(ord a o).mpr m,o,d⟩⟩

theorem RelativeL.overReals_named (h : TransitiveZF M) (hx : Expr M S x) :
    Named M S fun v => x v ∈ overReals M := by
  have R : family (reals M) ∈ hullOf M S := by
    apply hull_by_membership h (reals_mem h)
    have t := (Fragment.top 0).sub Fragment.Expr.omega
    apply (Fragment.Test.instantiate t h (e := id) (fun i => Expr.var M S i)).congr
    exact fun v hv => ((mem_internal_power (M := M)).trans (and_iff_right (hv 0))).symm
  have formula := (Fragment.top 2).mem
    (Fragment.level_of_step (fun e => e.step) (Fragment.top 1).weaken
      (Fragment.top 0).weaken.weaken)
  change Named M S fun v => ∃ a ∈ M, a.IsOrdinal ∧ x v ∈ level (family (reals M)) a
  apply Named.someValue
  apply (Hierarchy.ordinal_named h (top M S k)).and
  apply Fragment.Test.instantiate formula h
    (e := fun v => Fin.cons (x (drop v))
      (Fin.cons (family (reals M)) (fun _ => v 0)))
  intro i
  cases i using Fin.cases with
  | zero => exact hx.weaken
  | succ i =>
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_succ,Fin.cons_zero] using hull_expr (n := k+1) R
    | succ _ => simpa only [Fin.cons_succ] using top M S k

namespace ClassMap

/-- Relativize a graph formula, with no added parameters. -/
theorem lift (h : TransitiveZF M) (eq : N = overReals M) (S : Set V)
    (f : ClassMap N ∅) :
    ∃ g : ClassMap M S, ∀ a ∈ N, ∀ t ∈ N, g.act a t = f.act a t := by
  have sub : N ⊆ M := eq.symm ▸ (least_reals h).sub
  have dom {l : ℕ} {y : Env l → V} (hy : Expr M (hullOf M S) y) :
      Named M (hullOf M S) fun v => y v ∈ N := by
    rw [eq]
    exact overReals_named h hy
  obtain ⟨φ,e⟩ := ParameterPack.parameterFree
    (f.graph (top N ∅ 2) (top N ∅ 1).weaken (top N ∅ 0).weaken.weaken)
  let P (a t z : V) := a ∈ N ∧ t ∈ N ∧ z ∈ N ∧ f.act a t = z
  have test {n : ℕ} {a t z : Env n → V} (ha : Expr M (hullOf M S) a)
      (ht : Expr M (hullOf M S) t) (hz : Expr M (hullOf M S) z) :
      Named M (hullOf M S) fun v => P (a v) (t v) (z v) := by
    let u (v : Env n) : Env 3 := Fin.cons (a v) (Fin.cons (t v) (fun _ => z v))
    have terms : ∀ i, Expr M (hullOf M S) (fun v => u v i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i =>
        cases i using Fin.cases with
        | zero => simpa only [u,Fin.cons_succ,Fin.cons_zero] using ht
        | succ _ => simpa only [u,Fin.cons_succ] using hz
    apply ((dom ha).and ((dom ht).and ((dom hz).and
      (Named.instantiate sub dom φ terms)))).congr
    intro v _
    refine and_congr_right fun ma => and_congr_right fun mt =>
      and_congr_right fun mz => ?_
    exact (e _ (Definable.cons_mem ma (Definable.cons_mem mt (fun _ => mz)))).symm
  obtain ⟨g,d⟩ := totalize (S := S) h P test (fun _ _ _ _ u v => u.2.2.2.symm.trans v.2.2.2)
  exact ⟨g,fun a ma t mt =>
    d _ _ _ (sub (f.mem a ma t mt)) ⟨ma,mt,f.mem a ma t mt,rfl⟩⟩

end ClassMap
end Idempotent_Ultrafilters.Universe
