module

public import Idempotent_Ultrafilters.FragmentKeys

/-! # Comparison is absolute once a presentation is present -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Set Filter

variable {M N : Set V}

open RelativeL

variable {n : ℕ} {x y a b p q : V}

def Seen (M : Set V) (x : V) := ∃ a ∈ M, ∃ p ∈ M, Key a p x

def Earlier (M : Set V) (x y : V) :=
  ∃ a ∈ M, ∃ p ∈ M, Key a p x ∧ ∀ b ∈ M, ∀ q ∈ M, Key b q y → Before a p b q

theorem seen {x : Env n → V} (hx : Expr x) : Test fun M v => Seen M (x v) := by
  unfold Seen
  apply exValue
  apply exValue
  exact key (top n).weaken (top (n+1)) hx.weaken.weaken

theorem before {a p b q : Env n → V} (ha : Expr a) (hp : Expr p)
    (hb : Expr b) (hq : Expr q) :
    Test fun _ v => Before (a v) (p v) (b v) (q v) :=
  (ha.mem hb).or ((ha.eq hb).and ((hp.absolute hq).and (hp.eq hq).neg))

theorem earlier {x y : Env n → V} (hx : Expr x) (hy : Expr y) :
    Test fun M v => Earlier M (x v) (y v) := by
  unfold Earlier
  apply exValue
  apply exValue
  have a := (top n).weaken
  have p := top (n+1)
  apply (key a p hx.weaken.weaken).and
  apply allValue
  apply allValue
  have b := (top (n+2)).weaken
  have q := top (n+3)
  exact (key b q hy.weaken.weaken.weaken.weaken).imp
    (before a.weaken.weaken p.weaken.weaken b q)

theorem Earlier.sound (d : Closed M) (e : Earlier M x y) : Compare Key x y := by
  obtain ⟨a,ma,p,_,k,h⟩ := e
  refine ⟨a,p,k,fun b q j => ?_⟩
  rcases k.1.mem_trichotomous j.1 with l | l | l
  · exact Or.inl l
  · subst b
    exact h _ ma q (d.includes ma j).1 j
  · have mb := d.cert.1 ma l
    exact h b mb q (d.includes mb j).1 j

theorem Seen.contains (d : Closed M) (h : Seen M y) (e : Compare Key x y) :
    Earlier M x y ∧ x ∈ M := by
  obtain ⟨b,mb,q,_,j⟩ := h
  obtain ⟨a,p,k,t⟩ := e
  obtain ⟨ma,mp,mx⟩ := d.earlier mb (t b q j) k
  exact ⟨⟨a,ma,p,mp,k,fun i _ r _ => t i r⟩,mx⟩

end Idempotent_Ultrafilters.Universe.Fragment
