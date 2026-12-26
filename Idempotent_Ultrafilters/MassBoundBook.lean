module

public import Idempotent_Ultrafilters.MassDemand

/-! # A single internal registry of all affordable finite return windows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set

open Filter Demand

variable {M : Set V} {H B P : V} {w : V → ℝ}

def Paid (M : Set V) (H : V) (w : V → ℝ) (a : V) (n : ℕ) :=
  ∀ᶠ i in atTop, frac (start a) (start a) < w (window M H a n i)

structure Book (M : Set V) (H B : V) (w : V → ℝ) (P : V) : Prop where
  inside : P ∈ M
  sound : ∀ b ∈ P, Valid M (masks M) B (leftPart b) ∧ Paid M H w (leftPart b) (num (rightPart b))
  complete : ∀ g ∈ masks M, ∀ F, FiniteV F → F ⊆ ZFSet.prod (masks M) B →
    ∀ U ∈ masks M, ∀ k n, Paid M H w (code g F U k) n →
      ZFSet.pair (code g F U k) (nat n) ∈ P

theorem paid_def (h : TransitiveZF M) (mh : H ∈ M) (hw : Charge M (world M H) w)
    {l} {b : Env l → V} (tb : Term M b) :
    Definable M fun v => Paid M H w (leftPart (b v)) (num (rightPart (b v))) := by
  simp only [Paid,eventually_atTop]
  apply exNat h
  apply allNat h
  have i := (first M (l+1)).num h
  apply (Diagonal.le ((first M l).num h).lift i).imp
  have a := tb.weaken.weaken.leftPart h
  have k := (((a.rightPart h).rightPart h).rightPart h).num h
  have z := window_term h mh a ((tb.weaken.weaken.rightPart h).num h) i
  exact (Cut.fraction h k k).lt (hw.coded z) h

theorem book_exists (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M)
    (hw : Charge M (world M H) w) : ∃ P, Book M H B w P := by
  obtain ⟨D,md,vd,d⟩ := registry h mb (masks_mem h)
  obtain ⟨J,mj,j⟩ := cross_mem h md h.infinity
  let P := ZFSet.sep (fun b => Paid M H w (leftPart b) (num (rightPart b))) J
  have mp : P ∈ M :=
    ((Term.param mj).comprehend h (fun _ b => Paid M H w (leftPart b) (num (rightPart b)))
      (paid_def h mh hw (first M 0))).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  refine ⟨P,mp,fun b hb => ⟨?_,(ZFSet.mem_sep.mp hb).2⟩,?_⟩
  · obtain ⟨a,ma,z,_,rfl⟩ := (j b).mp (ZFSet.mem_sep.mp hb).1
    rw [leftPart_pair]
    exact vd a ma
  intro g mg F fe sub U mu k n p
  apply ZFSet.mem_sep.mpr
  exact ⟨(j _).mpr ⟨_,d g mg F fe sub U mu k,_,nat_mem_omega n,rfl⟩,
    by simpa only [leftPart_pair,rightPart_pair,num_nat] using p⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
