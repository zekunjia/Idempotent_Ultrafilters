module

public import Idempotent_Ultrafilters.MassFiniteStep
public import Idempotent_Ultrafilters.MassMaximal

/-! # A law realizing all internally specified rows over a free base -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

variable {H : V} {v : Mixed.Family}

theorem Good.base (h : TransitiveZF M) (hc : InternalChoice M) (mh : H ∈ M)
    (free : FreeBase (reals M) v) :
    ∃ w, Charge M (world M H) w ∧ Good M H (family v) ∅ w := by
  obtain ⟨w,hw,iv⟩ := Invariant.base h hc mh
  refine ⟨w,hw,iv _,fun _ m => False.elim (ZFSet.notMem_empty _ m),?_⟩
  intro F _ sub U mu k ε he
  obtain ⟨X,mx,rfl⟩ := mem_family_iff.mp mu
  obtain ⟨n,nx,nk⟩ : (X ∩ {m | k ≤ m}).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun e => free.empty (e ▸ free.inter mx (free.tails k)))
  refine ⟨n,Filter.Eventually.of_forall fun i => ?_⟩
  have eq : trial M H F (real X) k n i = world M H := by
    ext x
    rw [mem_trial]
    refine and_iff_left_of_imp fun _ => ⟨n,le_rfl,nk,mem_real.mpr nx,?_⟩
    intro a ma
    obtain ⟨_,_,b,mb,_⟩ := ZFSet.mem_prod.mp (sub ma)
    exact False.elim (ZFSet.notMem_empty b mb)
  rw [eq,hw.total]
  exact sub_lt_self _ he

/-- Maximality is only required among laws agreeing on previously
active events. No enumeration of the labels in the ambient model is
needed. Every row over the resulting algebra has an answer. -/
theorem full_law (h : TransitiveZF M) (hc : InternalChoice M) (mh : H ∈ M)
    (mv : family v ∈ M) (free : FreeBase (reals M) v) :
    ∃ B ∈ M, B ⊆ H ∧ ∃ w, Charge M (world M H) w ∧ Good M H (family v) B w ∧
      ∀ t ∈ H, Ready M H B w t → t ∈ B := by
  obtain ⟨B,mb,sub,w,hw,good,best⟩ := maximal (Good := Good M H (family v)) h hc mh
    (fun tb tc => Good.definable h mh mv tb tc)
    (fun _ mb sb _ _ hv hz eq g => g.transfer_ground h mh mb sb hz hv eq)
    (Good.base h hc mh free) (Good.local_closure h mh)
  refine ⟨B,mb,sub,w,hw,good,fun t ht r => ?_⟩
  by_contra fresh
  have step := finite_step h mh mb sub ht fresh mv free hw good r
  obtain ⟨z,hz,gz,agree⟩ := extend_of_step h hc mh mb sub ht fresh mv
    ⟨_,mem_family.mpr free.univ⟩ hw good r step
  have le := best _ (insert_mem h (h.transitive mh ht) mb)
    (fun _ hb => ZFSet.mem_insert_of_mem t hb)
    (fun _ hx => (ZFSet.mem_insert_iff.mp hx).elim (fun e => e.symm ▸ ht) (fun e => sub e))
    z hz gz agree
  exact fresh (le (ZFSet.mem_insert _ _))

end Idempotent_Ultrafilters.Universe.Mass
