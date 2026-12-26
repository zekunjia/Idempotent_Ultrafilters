module

public import Idempotent_Ultrafilters.NumericalBits
public import Idempotent_Ultrafilters.SatAll
public import Idempotent_Ultrafilters.SatUpdate
public import Idempotent_Ultrafilters.LambdaOpRows

/-! # The binary diagonal of a sequence of partial satisfaction tables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {Y : C.Num → C.Num → Prop}

namespace Binary

/-- Read formula p at stage p+1 and discard assignment coordinates
that the formula does not use. -/
theorem diagonal_bits [C.DomainLaws] (y : Binary C Y) :
    ∃ t : C.Real, C.Bits t ∧ ∀ p s,
      C.satAt t p s ↔ Y (C.succ p) (C.cell p s) := by
  obtain ⟨t,b,h⟩ := Numeric.bits
    (P := fun z => Y (C.succ (C.left z)) (C.cell (C.left z) (C.right z)))
    (y.on Poly.last.left.succ (Poly.last.left.cell Poly.last.right))
  refine ⟨t,b,fun p s => ?_⟩
  exact (h (C.pair p (C.trim p s))).trans (by simp [Frame.cell])

/-- Stabilization follows by internal induction if agreement up to one
rank propagates to agreement up to its successor. -/
theorem stabilize_cells (y : Binary C Y) (hu : C.Projects)
    (step : ∀ r,
      (∀ p s, C.LT p r → (Y r (C.cell p s) ↔ Y (C.succ r) (C.cell p s))) →
      ∀ p s, C.LT p (C.succ r) →
        (Y (C.succ r) (C.cell p s) ↔ Y (C.succ (C.succ r)) (C.cell p s))) :
    ∀ r p s, C.LT p r → (Y r (C.cell p s) ↔ Y (C.succ p) (C.cell p s)) := by
  let stable (r : C.Num) := ∀ p s, C.LT p r →
    (Y r (C.cell p s) ↔ Y (C.succ r) (C.cell p s)) ∧
    (Y r (C.cell p s) ↔ Y (C.succ p) (C.cell p s))
  have d : Numeric C [N] (fun e => stable e.2) := by
    unfold stable
    apply Numeric.all hu
    apply Numeric.all hu
    have r : Poly C [N,N,N] (fun e => (e.1.1.2 : C.Num)) := Poly.last.wk.wk
    have p : Poly C [N,N,N] (fun e => (e.1.2 : C.Num)) := Poly.last.wk
    have z := p.cell Poly.last
    exact (p.lt r).imp (((y.on r z).iff (y.on r.succ z)).and
      ((y.on r z).iff (y.on p.succ z)))
  have all : ∀ r, stable r := by
    apply Numeric.induct (P := stable) d
    · exact fun p _ lt => False.elim (lt (C.zero_le p))
    intro r ih p s lt
    refine ⟨step r (fun p s h => (ih p s h).1) p s lt,?_⟩
    rcases C.le_succ_split _ r ((C.succ_le _ _).mpr lt) with h | h
    · have old := ih p s ((C.succ_le _ _).mp h)
      exact old.1.symm.trans old.2
    · rw [h]
  exact fun r p s h => (all r p s h).2

end Binary

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
