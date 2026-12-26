module

public import Idempotent_Ultrafilters.WirePair
public import Idempotent_Ultrafilters.Ports

/-! # A selector with an address for every refinement -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Wire

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] {X : V}
  (S : Site M P) (u : Ports M X S.carrier)

open scoped Classical in
noncomputable def route (p : P) (x : V) : P :=
  if e : ∃ q ≤ p, u.port (S.code q) 0 = x then e.choose else p

theorem route_port {p q : P} (e : q ≤ p) :
    route S u p (u.port (S.code q) 0) = q := by
  have he : ∃ r ≤ p, u.port (S.code r) 0 = u.port (S.code q) 0 := ⟨q,e,rfl⟩
  rw [route,dite_eq_left he]
  exact S.inj (u.inj _ (S.point he.choose) _ (S.point q) 0 0 he.choose_spec.2).1

theorem route_le (p : P) (x : V) : route S u p x ≤ p := by
  unfold route
  split
  · rename_i he
    exact he.choose_spec.1
  · exact le_rfl

def Address (a x b : V) :=
  S.refines b a ∧ ZFSet.pair (ZFSet.pair b (nat 0)) x ∈ u.graph

theorem address_iff (p : P) (x : V) (q : P) :
    Address S u (S.code p) x (S.code q) ↔ q ≤ p ∧ u.port (S.code q) 0 = x := by
  unfold Address
  have e := u.atPort _ (S.point q) 0
  exact and_congr (S.law _ _) ⟨u.fn e,fun f => f ▸ e⟩

def Transition (a x b : V) :=
  Address S u a x b ∨ (a = b ∧ ¬ ∃ z ∈ S.carrier, Address S u a x z)

theorem transition_iff (p : P) (x : V) (q : P) :
    Transition S u (S.code p) x (S.code q) ↔ route S u p x = q := by
  have exists_iff : (∃ z ∈ S.carrier, Address S u (S.code p) x z) ↔
      ∃ r ≤ p, u.port (S.code r) 0 = x := by
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨r,rfl⟩ := (S.elements _).mp hz
      exact ⟨r,(address_iff S u _ _ _).mp e⟩
    · rintro ⟨r,e⟩
      exact ⟨_,S.point r,(address_iff S u _ _ _).mpr e⟩
  rw [Transition,exists_iff,address_iff,S.inj.eq_iff]
  constructor
  · rintro (⟨he,rfl⟩ | ⟨rfl,hn⟩)
    · exact route_port S u he
    · exact dite_eq_right hn
  · rintro rfl
    unfold route
    split
    · rename_i he
      exact Or.inl he.choose_spec
    · rename_i hn
      exact Or.inr ⟨rfl,hn⟩

variable {k : ℕ} {a x b : Env k → V}

theorem address_def (h : TransitiveZF M) (ha : Term M a) (hx : Term M x) (hb : Term M b) :
    Definable M fun v => Address S u (a v) (x v) (b v) :=
  (S.test hb ha).and
    ((Term.param u.inside).relation (hb.pair (Term.param (nat_mem_model h 0)) h) hx h)

theorem transition_def (h : TransitiveZF M) (ha : Term M a) (hx : Term M x) (hb : Term M b) :
    Definable M fun v => Transition S u (a v) (x v) (b v) := by
  unfold Transition
  apply (address_def S u h ha hx hb).or
  apply (ha.eq hb).and
  apply Definable.neg
  apply Tower.bex h (Term.param S.inside)
  exact address_def S u h ha.weaken hx.weaken (first M k)

noncomputable def selector (h : TransitiveZF M) : Selector S X where
  emit _ x := x
  next := route S u
  stays _ _ hx := hx
  test a x y b := x = y ∧ Transition S u a x b
  law p x _ q _ _ := and_congr Iff.rfl (transition_iff S u p x q)
  definable := fun ha hx hy hb => (hx.eq hy).and (transition_def S u h ha hx hb)
  same _ _ := rfl
  mono := route_le S u
  onto _ q e := ⟨_,u.mem _ (S.point q) 0,route_port S u e⟩

end Idempotent_Ultrafilters.Universe.Wire
