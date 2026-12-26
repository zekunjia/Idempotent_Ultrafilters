module

public import Idempotent_Ultrafilters.SatClauses
public import Idempotent_Ultrafilters.LambdaRegions

/-! # Existence of binary satisfaction tables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable (C : Frame indexed)

def HasSat (A : C.Num → Prop) : Prop := ∃ T, C.Bits T ∧ C.Clauses A T

def SatAll : Prop := ∀ b : C.Real, C.HasSat fun n => C.read b n = C.zero

variable {C}

theorem clauses_iff (A : C.Num → Prop) (T : C.Real) :
    C.Clauses A T ↔
    (∀ t u s, C.satAt T (C.pair (C.numeral 0) (C.pair t u)) s ↔ C.tv s t = C.tv s u) ∧
    (∀ t u s, C.satAt T (C.pair (C.numeral 1) (C.pair t u)) s ↔ C.LT (C.tv s t) (C.tv s u)) ∧
    (∀ k t s, k = C.numeral 2 ∨ C.LE (C.numeral 6) k →
      (C.satAt T (C.pair k t) s ↔ A (C.tv s t))) ∧
    (∀ p s, C.satAt T (C.pair (C.numeral 3) p) s ↔ ¬ C.satAt T p s) ∧
    (∀ p q s, C.satAt T (C.pair (C.numeral 4) (C.pair p q)) s ↔
      C.satAt T p s ∧ C.satAt T q s) ∧
    (∀ i p s, C.satAt T (C.pair (C.numeral 5) (C.pair i p)) s ↔
      ∃ m, C.satAt T p (C.put s i m)) :=
  ⟨fun h => ⟨h.eqn,h.less,h.pred,h.neg,h.both,h.quant⟩,
    fun ⟨a,b,c,d,f,g⟩ => ⟨a,b,c,d,f,g⟩⟩


end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
