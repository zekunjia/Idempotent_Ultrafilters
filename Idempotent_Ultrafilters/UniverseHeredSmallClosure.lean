module

public import Idempotent_Ultrafilters.UniverseHeredSmall
public import Idempotent_Ultrafilters.UniverseSmallUnion
public import Idempotent_Ultrafilters.UniverseChoice

/-!
# Closure of hereditary countability

An enumeration can have extra outputs. For such an index the empty set
is an admissible transitive container. Countable choice therefore suffices
to select all the containers simultaneously.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.HeredSmall

open ForcingName

variable {M : Set V} {x y : V}

theorem of_subset (h : TransitiveZF M) (mx : x ∈ M) {A : V}
    (ma : A ∈ M) (sa : SmallSet M A) (ta : A.IsTransitive) (sub : x ⊆ A) :
    HeredSmall M x := by
  refine ⟨insert x A,insert_mem h mx ma,ZFSet.mem_insert _ _,sa.insert h mx,?_⟩
  intro y hy z hz
  apply ZFSet.mem_insert_of_mem
  rcases ZFSet.mem_insert_iff.mp hy with rfl|hy
  · exact sub hz
  · exact ta _ hy hz

theorem mk_dc (h : TransitiveZF M) (dc : DependentChoice M) (mx : x ∈ M)
    (sx : SmallSet M x) (sub : ∀ y ∈ x, HeredSmall M y) : HeredSmall M x := by
  obtain ⟨f,mf,fn,onto⟩ := sx
  let P (i : ℕ) (A : V) := SmallSet M A ∧ A.IsTransitive ∧
    (applyGraph f (nat i) ∈ x → applyGraph f (nat i) ∈ A)
  have test : Definable M (fun v : Env 2 => P (num (v 0)) (v 1)) := by
    have a := Term.var M (1 : Fin 2)
    have y := (Term.param mf).app ((first M 1).num h) h (fun _ _ => fn)
    exact (small_def h a).and ((Hierarchy.transitive_def h a).and
      ((y.mem (Term.param mx)).imp (y.mem a)))
  have total (i) : ∃ A ∈ M, P i A := by
    by_cases e : applyGraph f (nat i) ∈ x
    · obtain ⟨A,ma,hy,sa,ta⟩ := sub _ e
      exact ⟨A,ma,sa,ta,fun _ => hy⟩
    · exact ⟨∅,h.empty,SmallSet.empty h,fun y hy => (ZFSet.notMem_empty y hy).elim,
        fun hy => (e hy).elim⟩
  obtain ⟨s,ms,ps⟩ := choose_sequence h dc test total
  refine of_subset h mx (h.unions _ (Fusion.range_mem h ms))
    (SmallSet.union h dc ms (fun i => (ps i).1)) ?_ ?_
  · intro y hy z hz
    obtain ⟨A,ha,hy⟩ := ZFSet.mem_sUnion.mp hy
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ha
    exact ZFSet.mem_sUnion.mpr ⟨_,ha,(ps i).2.1 y hy hz⟩
  · intro y hy
    obtain ⟨i,hi⟩ := onto y hy
    rw [← fn.apply_eq hi] at hy ⊢
    exact ZFSet.mem_sUnion.mpr ⟨s i,ZFSet.mem_range.mpr ⟨i,rfl⟩,(ps i).2.2 hy⟩

theorem mk (h : TransitiveZF M) (hc : InternalChoice M) (mx : x ∈ M)
    (sx : SmallSet M x) (sub : ∀ y ∈ x, HeredSmall M y) : HeredSmall M x :=
  mk_dc h (hc.dependentChoice h) mx sx sub

theorem unordered (h : TransitiveZF M) (hc : InternalChoice M)
    (hx : HeredSmall M x) (hy : HeredSmall M y) : HeredSmall M {x,y} := by
  apply mk h hc (h.pairing _ (hx.mem h) _ (hy.mem h))
    (((SmallSet.empty h).insert h (hy.mem h)).insert h (hx.mem h))
  intro z hz
  rcases ZFSet.mem_pair.mp hz with rfl|rfl
  · exact hx
  · exact hy

theorem pair (h : TransitiveZF M) (hc : InternalChoice M)
    (hx : HeredSmall M x) (hy : HeredSmall M y) : HeredSmall M (ZFSet.pair x y) := by
  have singleton : HeredSmall M {x} := by simpa using unordered h hc hx hx
  exact unordered h hc singleton (unordered h hc hx hy)

theorem of_omega_subset (h : TransitiveZF M) (mx : x ∈ M) (sub : x ⊆ ZFSet.omega) :
    HeredSmall M x := by
  refine of_subset h mx h.infinity (SmallSet.omega h) ?_ sub
  intro y hy z hz
  obtain ⟨n,rfl⟩ := mem_omega.mp hy
  obtain ⟨m,_,rfl⟩ := mem_nat_iff.mp hz
  exact nat_mem_omega m

theorem omega (h : TransitiveZF M) : HeredSmall M ZFSet.omega :=
  of_omega_subset h h.infinity (fun _ e => e)

theorem real (h : TransitiveZF M) {X : Set ℕ} (hx : X ∈ reals M) :
    HeredSmall M (Universe.real X) :=
  of_omega_subset h hx (real_subset_omega X)

end Idempotent_Ultrafilters.Universe.HeredSmall
