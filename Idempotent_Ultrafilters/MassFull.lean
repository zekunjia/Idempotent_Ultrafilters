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

/-- Saturate any invariant recurrent seed, retaining every active price.
The seed itself need not already answer all ready rows. -/
theorem full_law_above (h : TransitiveZF M) (hc : InternalChoice M) (mh : H ∈ M)
    (mv : family v ∈ M) (free : FreeBase (reals M) v)
    {B : V} {w : V → ℝ} (mb : B ∈ M) (sb : B ⊆ H)
    (hw : Charge M (world M H) w) (good : Good M H (family v) B w) :
    ∃ D ∈ M, B ⊆ D ∧ D ⊆ H ∧ ∃ z, Charge M (world M H) z ∧ Good M H (family v) D z ∧
      (∀ E ∈ active M H B, z E = w E) ∧ ∀ t ∈ H, Ready M H D z t → t ∈ D := by
  obtain ⟨D,md,inc,sub,z,hz,gz,prices,best⟩ :=
    maximal_above (Good := Good M H (family v)) h hc mh
    (fun tb tc => Good.definable h mh mv tb tc)
    (fun _ mb sb _ _ hv hz eq g => g.transfer_ground h mh mb sb hz hv eq)
    mb sb hw good (Good.local_closure h mh)
  refine ⟨D,md,inc,sub,z,hz,gz,prices,fun t ht r => ?_⟩
  by_contra fresh
  have step := finite_step h mh md sub ht fresh mv free hz gz r
  obtain ⟨u,hu,gu,agree⟩ := extend_of_step h hc mh md sub ht fresh mv
    ⟨_,mem_family.mpr free.univ⟩ hz gz r step
  have le := best _ (insert_mem h (h.transitive mh ht) md)
    (fun _ hb => ZFSet.mem_insert_of_mem t hb)
    (fun _ hx => (ZFSet.mem_insert_iff.mp hx).elim (fun e => e.symm ▸ ht) (fun e => sub e))
    u hu gu agree
  exact fresh (le (ZFSet.mem_insert _ _))

/-- Starting with the empty label set gives an unrestricted full law. -/
theorem full_law (h : TransitiveZF M) (hc : InternalChoice M) (mh : H ∈ M)
    (mv : family v ∈ M) (free : FreeBase (reals M) v) :
    ∃ B ∈ M, B ⊆ H ∧ ∃ w, Charge M (world M H) w ∧ Good M H (family v) B w ∧
      ∀ t ∈ H, Ready M H B w t → t ∈ B := by
  obtain ⟨u,hu,seed⟩ := Good.base h hc mh free
  obtain ⟨B,mb,_,sub,w,hw,good,_,full⟩ :=
    full_law_above h hc mh mv free h.empty (ZFSet.empty_subset H) hu seed
  exact ⟨B,mb,sub,w,hw,good,full⟩

end Idempotent_Ultrafilters.Universe.Mass
