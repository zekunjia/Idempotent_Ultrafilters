module

public import Idempotent_Ultrafilters.LambdaRanked
public import Idempotent_Ultrafilters.NumericalJoined

/-!
# Ranked satisfaction with a joined input

Column zero of the oracle reads a fixed base, and every other column
reads the variable real. Satisfaction requires an actual ranked table
in the model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ : Ctx}

def joinTerm (B X : Term Γ R) : Term Γ R :=
  let n : Term (N :: Γ) N := .var .zero
  let i := Term.app (.prim (Primrec.fst.comp Primrec.unpair)) n
  let j := Term.app (.prim (Primrec.snd.comp Primrec.unpair)) n
  .lam (Search.pick i (B.wk.app j) (X.wk.app j))

def holdsAt (B X : Term Γ R) (e : Term Γ N) : Form Γ :=
  let r := Term.app (.prim (Primrec.fst.comp Primrec.unpair)) e
  let z := Term.app (.prim (Primrec.snd.comp Primrec.unpair)) e
  .ex R (.and (ranked (joinTerm B X).wk (.var .zero)) (lookup (.var .zero) r.wk z.wk))

namespace Chain

variable (C : Chain)

variable {C} {a : Assignment C.tower Γ}

theorem Framed.val_join {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
    (d : C.Framed indexed) {a : Assignment C.tower Γ} (B X : Term Γ R) (n : C.Num) :
    apply C (C.val a (joinTerm B X)) n = C.zero ↔ d.model.joined (C.val a B) (C.val a X) n := by
  obtain ⟨v, rfl⟩ := embed_surjective C N n
  simp only [joinTerm, val_lam, Search.pick, val_app, val_wk]
  exact d.model.pick_zero_iff (d.model.left (embed C v)) (apply C (C.val a B) (d.model.right (embed C v)))
    (apply C (C.val a X) (d.model.right (embed C v)))

theorem val_join (B X : Term Γ R) (n : C.Num) :
    apply C (C.val a (joinTerm B X)) n = C.zero ↔ C.frame.joined (C.val a B) (C.val a X) n :=
  C.indexedFrame.val_join B X n

theorem holds_at (B X : Term Γ R) (e : Term Γ N) :
    C.Holds a (holdsAt B X e) ↔ ∃ t : Elem C R,
      C.frame.Ranked (C.frame.joined (C.val a B) (C.val a X)) t ∧
      C.frame.column t (C.frame.left (C.val a e)) (C.frame.right (C.val a e)) := by
  have j : (fun n => apply C (C.val a (joinTerm B X)) n = C.zero) =
      C.frame.joined (C.val a B) (C.val a X) := by
    funext n
    exact propext (val_join B X n)
  rw [holdsAt, holds_ex, (embed_surjective C R).exists]
  apply exists_congr
  intro t
  rw [holds_and, holds_ranked, holds_lookup, val_wk, val_wk, val_wk, j]
  rfl

end Chain

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
