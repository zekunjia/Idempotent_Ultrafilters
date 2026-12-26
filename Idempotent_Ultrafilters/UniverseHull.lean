module

public import Idempotent_Ultrafilters.UniverseSeedLimit
public import Idempotent_Ultrafilters.UniverseSafety
public import Idempotent_Ultrafilters.ForcingHull

/-! # Pairing and unions do not create new reals over the generic family -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName ForcingName.Formula Set

variable {M : Set V} {G : Set (Reservoir M)}

theorem Safe.real_mem {X : Set ℕ} (hs : Safe M (real X)) (h : TransitiveZF M) :
    X ∈ reals M := by
  obtain ⟨t,ht,he⟩ := hs 0
  have hr : RealTerm M (fun _ : Env 0 => {n | nat n ∈ t}) :=
    realAbstraction h _ (((first M 0).num h).mem (Term.param ht))
  have hx : X = {n | nat n ∈ t} := Set.ext fun n => mem_real.symm.trans (he n)
  rw [hx]
  exact hr.closed Fin.elim0 (fun i => Fin.elim0 i)

theorem Generic.union_all (hg : Generic G) (h : TransitiveZF M) :
    ZFSet.sUnion (family (genericFamily G)) = ZFSet.omega := by
    ext z
    rw [ZFSet.mem_sUnion,mem_omega]
    constructor
    · rintro ⟨y,hy,hz⟩
      obtain ⟨X,_,rfl⟩ := mem_family_iff.mp hy
      exact mem_omega.mp (real_subset_omega X hz)
    · rintro ⟨n,rfl⟩
      exact ⟨_,mem_family.mpr (hg.free h).univ,mem_real.mpr (mem_univ _)⟩

theorem Generic.safe (hg : Generic G) (h : TransitiveZF M) :
    Safe M (family (genericFamily G)) := by
  have hu := hg.union_all h
  intro k
  cases k with
  | zero =>
    refine ⟨_,h.empty,fun n => ⟨fun e => ?_,fun e => (ZFSet.notMem_empty _ e).elim⟩⟩
    obtain ⟨X,⟨p,_,rfl⟩,he⟩ := mem_family_iff.mp e
    exfalso
    apply p.inf
    apply (finite_Iio n).subset
    intro i hi
    have ht : nat i ∈ real p.val := mem_real.mpr hi
    rw [he] at ht
    exact nat_mem.mp ht
  | succ k =>
    rw [Function.iterate_succ_apply,hu]
    exact safe_ground h h.infinity k

theorem hull_safe (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hg : Generic G) : ∀ y ∈ hull (seed M), Safe M (y.val G) := by
  apply hull_induct
  · intro x hx
    have hv : x.val G ∈ model (seed M) G := ⟨x,hx,rfl⟩
    rw [seed_value h hm hc hg] at hv
    rcases hv with he | he
    · rw [he]
      exact hg.safe h
    · exact safe_ground h he
  · intro x y hx hy
    rw [Name.val_pair hg.1.inhabited]
    exact hx.pair hy h
  · intro x hx
    rw [Name.val_union hg.1]
    exact hx.union

theorem hull_reals (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hg : Generic G) : reals M = reals (model (hull (seed M)) G) := by
  ext X
  constructor
  · intro hx
    exact ⟨_,hull_start ((seed_names h hm).ground _ hx),Name.val_ground hg.1.inhabited _⟩
  · intro hx
    obtain ⟨x,he,e⟩ := mem_reals.mp hx
    have hs := hull_safe h hm hc hg x he
    change x.val G = real X at e
    rw [e] at hs
    exact hs.real_mem h

end Idempotent_Ultrafilters.Universe
