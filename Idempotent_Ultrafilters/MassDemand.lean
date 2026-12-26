module

public import Idempotent_Ultrafilters.MassGoodCode

/-! # Coding finite translated return demands and their precision -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

namespace Demand

variable {H B W a : V}

noncomputable def code (g F U : V) (k : ℕ) :=
  ZFSet.pair g (ZFSet.pair F (ZFSet.pair U (nat k)))

noncomputable def mask (a : V) := leftPart a
noncomputable def tests (a : V) := leftPart (rightPart a)
noncomputable def base (a : V) := leftPart (rightPart (rightPart a))
noncomputable def start (a : V) := num (rightPart (rightPart (rightPart a)))

def Valid (M : Set V) (W B a : V) :=
  mask a ∈ masks M ∧ FiniteV (tests a) ∧ tests a ⊆ ZFSet.prod (masks M) B ∧ base a ∈ W

noncomputable def window (M : Set V) (H a : V) :=
  trial M H (tests a) (base a) (start a)

def respects (M : Set V) (H B a : V) (v : V → ℝ) :=
  ∀ A ∈ active M H B, v (inverse (world M H) (turn M H (mask a)) A) = v A

theorem window_term (h : TransitiveZF M) (mh : H ∈ M) : WindowTerm M (window M H) := by
  intro k a n i ta tn ti
  have f := ta.rightPart h
  have u := f.rightPart h
  exact trial_term h mh (f.leftPart h) (u.leftPart h) ((u.rightPart h).num h) tn ti

theorem registry (h : TransitiveZF M) (mb : B ∈ M) (mw : W ∈ M) :
    ∃ D ∈ M, (∀ a ∈ D, Valid M W B a) ∧
      ∀ g ∈ masks M, ∀ F, FiniteV F → F ⊆ ZFSet.prod (masks M) B →
        ∀ U ∈ W, ∀ k, code g F U k ∈ D := by
  have mp : ZFSet.prod (masks M) B ∈ M :=
    ((Term.param (masks_mem h)).product (Term.param mb) h).closed Fin.elim0
      (fun i => Fin.elim0 i)
  obtain ⟨L,ml,el⟩ := Fine.finite_subsets h mp
  obtain ⟨P,mp,ep⟩ := cross_mem h mw h.infinity
  obtain ⟨Q,mq,eq⟩ := cross_mem h ml mp
  obtain ⟨D,md,ed⟩ := cross_mem h (masks_mem h) mq
  refine ⟨D,md,?_,fun g mg F fin sub U mu k =>
    (ed _).mpr ⟨_,mg,_,(eq _).mpr ⟨_,(el F).mpr ⟨sub,fin⟩,_,
      (ep _).mpr ⟨_,mu,_,nat_mem_omega k,rfl⟩,rfl⟩,rfl⟩⟩
  intro a ma
  obtain ⟨g,mg,b,mb,rfl⟩ := (ed a).mp ma
  obtain ⟨F,mf,c,mc,rfl⟩ := (eq b).mp mb
  obtain ⟨U,mu,k,_,rfl⟩ := (ep c).mp mc
  simp only [Valid,mask,tests,base,leftPart_pair,rightPart_pair]
  exact ⟨mg,((el F).mp mf).2,((el F).mp mf).1,mu⟩

end Demand

end Idempotent_Ultrafilters.Universe.Mass
