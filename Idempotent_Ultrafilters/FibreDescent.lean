module

public import Idempotent_Ultrafilters.Descent
public import Idempotent_Ultrafilters.Prefix
public import Mathlib.Order.Interval.Finset.Nat

/-! # Fibrewise admissibility and the relation on presented ultrafilters -/

@[expose] public section

namespace Idempotent_Ultrafilters

open Filter

namespace InnerFactor

variable {p q V W : Ultrafilter ℕ} {h : ℕ → ℕ}

/-- No restriction to an ultrafilter member is finite-to-one. -/
def Admissible (W : Ultrafilter ℕ) (h : ℕ → ℕ) :=
  Free (W.map h) ∧ ¬ ∃ A ∈ W, ∀ i : ℕ, {n ∈ A | h n = i}.Finite

theorem admissible_iff : Admissible W h ↔ Slow W h := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro b H
    by_contra e
    refine b ⟨_,Ultrafilter.compl_mem_iff_notMem.mpr e,fun i =>
      (Set.finite_Iic (H i)).subset ?_⟩
    rintro n ⟨a,rfl⟩
    exact Nat.le_of_not_gt a
  · rintro b ⟨A,a,d⟩
    choose H u using fun i => (d i).bddAbove
    apply Ultrafilter.compl_notMem_iff.mpr a
    exact Filter.mem_of_superset (b H) fun n hn ha => hn.not_ge (u (h n) ⟨ha,rfl⟩)

theorem exists_admissible (f : Free W) (e : ¬ PPoint W) : ∃ h, Admissible W h := by
  obtain ⟨h,d⟩ := exists_slow f e
  exact ⟨h,admissible_iff.mpr d⟩

structure Presentation (p : Ultrafilter ℕ) where
  a : ℕ → ℕ
  b : ℕ → ℕ
  outer : Ultrafilter ℕ
  inner : Ultrafilter ℕ
  free : Free p
  freeOuter : Free outer
  freeInner : Free inner
  bounded : ∀ n, b n ≤ n
  product : ∀ R, Product outer inner R ↔ (fun n => (a n, b n)) ⁻¹' R ∈ p
  noOuter : ∀ f : ℕ → ℕ, ¬ PPoint (outer.map f)
  noInner : ∀ f : ℕ → ℕ, ¬ PPoint (inner.map f)

theorem Presentation.strict (d : Presentation p) (e : Admissible d.inner h)
    {D : Set ℕ → Prop} (a : ArithReducible (d.inner.map h) D) :
    ∃ K, Strict K ∧ ∀ x, D x ↔ K x ∈ p := by
  obtain ⟨_,b⟩ := a.red
  exact strict_reduction_of_no_image d.noOuter d.freeOuter d.product d.bounded
    (admissible_iff.mp e) b

def Below (q p : Ultrafilter ℕ) :=
  Nonempty (Presentation q) ∧ ∃ d : Presentation p, ∃ h, Admissible d.inner h ∧
    ArithReducible (d.inner.map h) fun x => x ∈ q

theorem below_descends (e : Below q p) : Descends q p := by
  obtain ⟨_,d,_,a,b⟩ := e
  obtain ⟨_,t⟩ := b.red
  exact Descends.of_product d.noOuter d.freeOuter d.product d.bounded (admissible_iff.mp a) t

theorem wellFounded : WellFounded Below :=
  Subrelation.wf (fun e => below_descends e) wellFounded_descent

end InnerFactor

end Idempotent_Ultrafilters
