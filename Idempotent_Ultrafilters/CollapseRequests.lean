module

public import Idempotent_Ultrafilters.CollapseRestrict
public import Idempotent_Ultrafilters.InaccessibleCut

/-! # Encoding countable families of extension requests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse
variable {D : Set V} {K R : V}

theorem core_condition (e : InaccessibleCut M D K) (p : Condition K) : p.val ∈ D := by
  apply finiteV_mem e.core p.fin
  intro z hz
  obtain ⟨x,hx,i,hi,y,hy,rfl⟩ := p.row z hz
  have hx' := ((e.ordinals _).mp hx).1
  exact ordered_mem e.core (ordered_mem e.core hx' (e.core.transitive e.core.infinity hi))
    (e.core.transitive hx' hy)

theorem request_book (h : TransitiveZF M) (hk : K ∈ M) (hr : R ∈ M) :
    ∃ B ∈ M, ∀ p : Condition K, ∀ n : ℕ, ∀ y,
      ZFSet.pair (ZFSet.pair p.val (nat n)) y ∈ B ↔
        ∃ q : Condition K, q.val = y ∧ q ≤ p ∧ ZFSet.pair (nat n) y ∈ R := by
  let S := site h hk
  have point (p : Condition K) : p.val ∈ S.carrier :=
    (carrier h hk).choose_spec.2 _ |>.mpr ⟨p,rfl⟩
  obtain ⟨U,hu,eu⟩ := Fusion.bound h S.inside h.infinity
  let T (x y : V) := ∃ u ∈ S.carrier, ∃ i ∈ ZFSet.omega,
    x = ZFSet.pair u i ∧ u ⊆ y ∧ ZFSet.pair i y ∈ R
  have hd : Definable M (fun v : Env 2 => T (v 0) (v 1)) := by
    unfold T
    apply Tower.bex h (Term.param S.inside)
    apply Tower.bex h (Term.param h.infinity)
    have u := (first M 2).weaken
    have i := first M 3
    have y := (first M 0).weaken.weaken.weaken
    refine ((first M 1).weaken.weaken.eq (u.pair i h)).and
      (Definable.and ?_ ((Term.param hr).relation i y h))
    apply Tower.ball h u
    exact (first M 4).mem y.weaken
  obtain ⟨B,hb,eb⟩ := relation_set h hu S.inside hd
  refine ⟨B,hb,?_⟩
  intro p n y
  rw [eb]
  constructor
  · rintro ⟨a,_,b,hb',⟨u,_,i,_,e,hs,he⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    obtain ⟨q,eq⟩ := ((carrier h hk).choose_spec.2 _).mp hb'
    exact ⟨q,eq,show p.val ⊆ q.val by rwa [eq],he⟩
  · rintro ⟨q,rfl,hs,he⟩
    exact ⟨_,eu _ (point p) _ (nat_mem_omega n),_,point q,
      ⟨_,point p,_,nat_mem_omega n,rfl,hs,he⟩,rfl⟩

end Collapse

end Idempotent_Ultrafilters.Universe
