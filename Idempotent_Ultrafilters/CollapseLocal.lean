module

public import Idempotent_Ultrafilters.CollapseReflect
public import Idempotent_Ultrafilters.CollapseBound
public import Idempotent_Ultrafilters.RawClosedReals

/-! # The upper ordinal and countable decisions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K : V} {G : Set (P K)}

theorem regular (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) :
    ¬ SmallSet ((site h e.height).ext G) K :=
  regular_of_reflected e h hg (fun _ hr ht => reflect_dense e h hc hr ht hg)

theorem bounded (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) {A : V}
    (hs : A ⊆ K) (hm : SmallSet ((site h e.height).ext G) A) :
    ∃ a ∈ K, A ⊆ a :=
  small_bounded_of_reflected e h hg (fun _ hr ht => reflect_dense e h hc hr ht hg) hs hm

theorem local_decisions (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) {x : V} (hx : x ∈ M) :
    ∃ a ∈ K, ∀ n : ℕ, ∃ p ∈ G, (∀ z ∈ (decode K p).val, Row a z) ∧
      (site h e.height).Decided x n (decode K p).val := by
  let S := site h e.height
  obtain ⟨R,hr,er⟩ := relation_set h h.infinity S.inside
    (R := fun i p => S.Decided x (num i) p) (S.decided_def h hx)
  have mem (p : Condition K) (n : ℕ) :
      ZFSet.pair (nat n) p.val ∈ R ↔ S.Decided x n p.val := by
    rw [er]
    constructor
    · rintro ⟨a,_,b,_,hd,eq⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      rwa [num_nat] at hd
    · intro hd
      exact ⟨_,nat_mem_omega n,_,((carrier h e.height).choose_spec.2 _).mpr ⟨p,rfl⟩,
        by rwa [num_nat],rfl⟩
  have den (n : ℕ) (p : Condition K) :
      ∃ q : Condition K, q ≤ p ∧ ZFSet.pair (nat n) q.val ∈ R := by
    by_cases he : ∃ q : Condition K, q ≤ p ∧ S.memberAt q.val (S.standard (nat n)) x
    · obtain ⟨q,hq,hy⟩ := he
      exact ⟨q,hq,(mem _ _).mpr (Or.inl hy)⟩
    · refine ⟨p,le_rfl,(mem _ _).mpr (Or.inr ?_)⟩
      intro z hz hs hm
      obtain ⟨q,rfl⟩ := (S.elements _).mp hz
      exact he ⟨decode K q,hs,hm⟩
  obtain ⟨a,ha,he⟩ := reflect_dense e h hc hr den hg
  refine ⟨a,ha,?_⟩
  intro n
  obtain ⟨p,hp,hs,hd⟩ := he n
  exact ⟨p,hp,hs,(mem _ _).mp hd⟩

end Collapse

end Idempotent_Ultrafilters.Universe
