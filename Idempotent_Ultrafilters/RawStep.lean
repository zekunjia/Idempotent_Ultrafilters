module

public import Idempotent_Ultrafilters.RawName
public import Idempotent_Ultrafilters.UniverseTransitive

/-! # Positive matching of edges in coded names -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

def replies (R : V → V → V → Prop) (q u y : V) :=
  ∃ r ∈ S.carrier, S.refines r q ∧ ∃ b ∈ S.carrier, S.refines r b ∧
    ∃ v ∈ M, ZFSet.pair b v ∈ y ∧ R r u v

def matchSide (R : V → V → V → Prop) (p x y : V) :=
  ∀ a ∈ S.carrier, ∀ u ∈ M, ZFSet.pair a u ∈ x →
    ∀ q ∈ S.carrier, S.refines q p → S.refines q a → S.replies R q u y

def step (R : V → V → V → Prop) (p x y : V) :=
  S.matchSide R p x y ∧ S.matchSide (fun r v u => R r u v) p y x

def encoded (t p x y : V) := ZFSet.pair p (ZFSet.pair x y) ∈ t

def correct (t : V) :=
  ∀ p ∈ S.carrier, ∀ x ∈ M, ∀ y ∈ M, encoded t p x y → S.step (encoded t) p x y

def certified (p x y : V) :=
  ∃ t ∈ M, S.correct t ∧ encoded t p x y

def equal (p : P) (x y : V) := ((S.unpack x).equality (S.unpack y)).forces p

theorem match_iff (h : TransitiveZF M) {x y : V} (hx : x ∈ M) (hy : y ∈ M)
    (R : V → V → V → Prop) (p : P) :
    S.matchSide R (S.code p) x y ↔
      ∀ i : S.Edges x, ∀ q ≤ p, q ≤ i.1 → ∃ r ≤ q, ∃ j : S.Edges y,
        r ≤ j.1 ∧ R (S.code r) (S.target i) (S.target j) := by
  constructor
  · intro hs i q hq hqi
    obtain ⟨r,hr,hrq,b,hb,hrb,v,_,hv,he⟩ := hs _ (S.point _) _
      (child_inside h hx (S.edge i)) (S.edge i) _ (S.point q)
      ((S.law _ _).mpr hq) ((S.law _ _).mpr hqi)
    obtain ⟨r,rfl⟩ := (S.elements _).mp hr
    obtain ⟨b,rfl⟩ := (S.elements _).mp hb
    obtain ⟨j,rfl,rfl⟩ := S.get hv
    exact ⟨r,(S.law _ _).mp hrq,j,(S.law _ _).mp hrb,he⟩
  · intro hs a ha u _ hu q hq hp hqa
    obtain ⟨a,rfl⟩ := (S.elements _).mp ha
    obtain ⟨q,rfl⟩ := (S.elements _).mp hq
    obtain ⟨i,rfl,rfl⟩ := S.get hu
    obtain ⟨r,hr,j,hj,he⟩ := hs i q ((S.law _ _).mp hp) ((S.law _ _).mp hqa)
    exact ⟨_,S.point r,(S.law _ _).mpr hr,_,S.point _,(S.law _ _).mpr hj,_,
      child_inside h hy (S.edge j),S.edge j,he⟩
end Idempotent_Ultrafilters.Universe.Site
