module

public import Idempotent_Ultrafilters.MassGoodTrial

/-! # Local character of invariant, recurrent charges -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M : Set V} {H W A B F X C D s : V} {v w : V → ℝ}

/-- A stable sequence stays stable in a larger algebra under any charge
that agrees on its old algebra. -/
theorem Stream.transfer (hs : Stream C v s) (alg : Algebra M X C)
    (sub : C ⊆ D) (eq : ∀ E ∈ C, w E = v E) : Stream D w s := by
  obtain ⟨code,inside,stable⟩ := hs
  refine ⟨code,fun i => sub (inside i),fun k => ?_⟩
  obtain ⟨n,hn⟩ := stable k
  refine ⟨n,fun i hi j hj => ?_⟩
  rw [eq _ (alg.symm (inside i) (inside j))]
  exact hn i hi j hj

/-- A finite set of coordinates uses only finitely many labels, even
when the set contains both numerical and pair coordinates. -/
theorem finite_labels (B : V) (fin : FiniteV F) :
    ∃ D, FiniteV D ∧ D ⊆ B ∧ ∀ g t, ZFSet.pair g t ∈ F → t ∈ B → t ∈ D := by
  let D := ZFSet.sep (fun t => ∃ g, ZFSet.pair g t ∈ F) B
  refine ⟨D,?_,fun _ e => (ZFSet.mem_sep.mp e).1,
    fun g _ hg ht => ZFSet.mem_sep.mpr ⟨ht,g,hg⟩⟩
  have r := (show {z | z ∈ F}.Finite from fin).image rightPart
  apply r.subset
  intro t ht
  obtain ⟨_,g,hg⟩ := ZFSet.mem_sep.mp (show t ∈ D from ht)
  exact ⟨_,hg,rightPart_pair g t⟩

theorem finite_active (h : TransitiveZF M) (mh : H ∈ M)
    (ha : A ∈ active M H B) :
    ∃ D, FiniteV D ∧ D ⊆ B ∧ A ∈ active M H D := by
  obtain ⟨F,sub,fin,dep⟩ := finite_support h (coords_mem h mh) ha
  obtain ⟨D,fd,sd,keep⟩ := finite_labels B fin
  refine ⟨D,fd,sd,mem_supported.mpr ⟨(mem_supported.mp ha).1,dep.mono ?_⟩⟩
  intro z hz
  rcases mem_coords.mp (ZFSet.mem_inter.mp (sub hz)).1 with ⟨i,rfl⟩|⟨g,hg,t,ht,rfl⟩
  · exact nat_coords M D i
  · exact pair_coords hg (keep g t hz ht)

namespace Good

theorem local_closure (h : TransitiveZF M) (mh : H ∈ M) :
    ∀ B ∈ M, B ⊆ H → ∀ w, Charge M (world M H) w →
      (∀ F, FiniteV F → F ⊆ B → ∃ A ∈ M, F ⊆ A ∧ A ⊆ B ∧
        ∃ v, Charge M (world M H) v ∧ Good M H W A v ∧
          ∀ E ∈ active M H A, w E = v E) → Good M H W B w := by
  intro B _ sub w _ loc
  refine ⟨?_,?_,?_⟩
  · intro g hg E he
    obtain ⟨D,fd,sd,inD⟩ := finite_active h mh he
    obtain ⟨A,_,da,ab,v,_,good,eq⟩ := loc D fd sd
    have inA := active_mono M H da inD
    have inv := turn_active h mh (fun _ e => sub (ab e)) hg inA
    rw [eq _ inv,eq _ inA]
    exact good.1 g hg _ inA
  · intro t ht m
    obtain ⟨A,ma,ta,ab,v,_,good,eq⟩ := loc ({t} : V) (FiniteV.empty.insert t)
      (fun _ e => (ZFSet.mem_singleton.mp e).symm ▸ ht)
    exact (good.2.1 t (ta (ZFSet.mem_singleton.mpr rfl)) m).transfer
      (active_alg h mh ma) (active_mono M H ab) eq
  · intro F fin inc U hu k ε he
    obtain ⟨D,fd,sd,keep⟩ := finite_labels B fin
    obtain ⟨A,ma,da,ab,v,_,good,eq⟩ := loc D fd sd
    have inc' : F ⊆ ZFSet.prod (masks M) A := by
      intro z hz
      obtain ⟨g,hg,t,ht,rfl⟩ := ZFSet.mem_prod.mp (inc hz)
      exact ZFSet.pair_mem_prod.mpr ⟨hg,da (keep _ _ hz ht)⟩
    obtain ⟨n,ev⟩ := good.2.2 F fin inc' U hu k ε he
    refine ⟨n,ev.mono fun i hi => ?_⟩
    rw [eq _ (trial_active h mh ma (fun _ e => sub (ab e)) good.2.1 fin inc' U k n i)]
    exact hi

theorem transfer (good : Good M H W B v) (h : TransitiveZF M) (mh : H ∈ M)
    (mb : B ∈ M) (sub : B ⊆ H) (hw : Charge M (world M H) w) (hv : Charge M (world M H) v)
    (eq : ∀ E ∈ active M H B, w E = v E) : Good M H W B w :=
  local_closure h mh B mb sub w hw fun _ _ inc => ⟨B,mb,inc,fun _ e => e,v,hv,good,eq⟩

theorem transfer_ground (good : Good M H W B v) (h : TransitiveZF M) (mh : H ∈ M)
    (mb : B ∈ M) (sub : B ⊆ H) (hw : Charge M (world M H) w) (hv : Charge M (world M H) v)
    (eq : ∀ E ∈ M, w E = v E) : Good M H W B w :=
  good.transfer h mh mb sub hw hv
    fun E he => eq E (h.transitive (active_alg h mh mb).family he)

end Good

end Idempotent_Ultrafilters.Universe.Mass
