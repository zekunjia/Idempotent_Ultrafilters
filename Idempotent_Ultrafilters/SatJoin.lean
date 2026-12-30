module

public import Idempotent_Ultrafilters.LambdaJoined
public import Idempotent_Ultrafilters.NumericalBits
public import Idempotent_Ultrafilters.NumericalMixed

/-!
# Even and odd columns of a joint oracle

Parity chooses the input and halving gives its argument. The two numberings
of the joint oracle admit primitive recursive translations in both directions;
invertibility on addresses is not required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

open Frame

variable {Γ : Ctx}

def interleave (B X : Term Γ R) : Term Γ R :=
  .lam (.app (.prim (Primrec.nat_min.comp Primrec.id (Primrec.const 1)))
    ((joinTerm B X).wk.app (.app (.prim mixPr) (.var .zero))))

namespace Chain

variable (C : Chain)

theorem Framed.interleave_bits {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
    (d : C.Framed indexed) {a : Assignment C.tower Γ} (B X : Term Γ R) :
    d.model.Bits (C.val a (interleave B X)) := by
  intro n
  obtain ⟨v,rfl⟩ := embed_surjective C N n
  change d.model.LE (apply C (C.val a (interleave B X)) (embed C v)) _
  simp only [interleave, val_lam, val_app, val_wk]
  exact d.model.sign_bound (apply C (C.val a (joinTerm B X)) (C.unary mixPr (embed C v)))

theorem Framed.val_interleave {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
    (d : C.Framed indexed) {a : Assignment C.tower Γ} (B X : Term Γ R) (n : C.Num) :
    apply C (C.val a (interleave B X)) n = C.zero ↔ d.model.mixed (C.val a B) (C.val a X) n := by
  obtain ⟨v, rfl⟩ := embed_surjective C N n
  simp only [interleave, val_lam, val_app, val_wk]
  exact (d.model.min_one _).trans (d.val_join (a := a) B X (C.unary mixPr (embed C v)))

theorem val_interleave {C : Chain} {a : Assignment C.tower Γ} (B X : Term Γ R) (n : C.Num) :
    apply C (C.val a (interleave B X)) n = C.zero ↔ C.frame.mixed (C.val a B) (C.val a X) n :=
  C.indexedFrame.val_interleave B X n

end Chain

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
