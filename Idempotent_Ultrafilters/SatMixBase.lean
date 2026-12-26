module

public import Idempotent_Ultrafilters.LambdaRegister

/-! # Pairing and interleaving two oracle columns -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {Γ Δ Θ : Ctx} {σ τ : Ty}

theorem mixPr : Primrec (fun n : ℕ => Nat.pair (n % 2) (n / 2)) :=
  Primrec₂.natPair.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2))

variable (C)

def joined (B X : C.Real) (n : C.Num) : Prop :=
  (C.left n = C.zero ∧ C.read B (C.right n) = C.zero) ∨
  (C.left n ≠ C.zero ∧ C.read X (C.right n) = C.zero)

theorem pick_zero_iff (i b x : C.Num) :
    C.binary Search.pickPrim (C.pair b x) i = C.zero ↔
      (i = C.zero ∧ b = C.zero) ∨ (i ≠ C.zero ∧ x = C.zero) := by
  cases indexed with
  | false =>
    by_cases e : i = C.zero
    · rw [(show C.binary Search.pickPrim (C.pair b x) i = b from
        (C.localRules rfl).pickLeft b x i C.zero e)]
      simp only [e, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    · rw [(show C.binary Search.pickPrim (C.pair b x) i = x from
        (C.localRules rfl).pickRight b x i C.zero e)]
      simp only [e, false_and, ne_eq, not_false_eq_true, true_and, false_or]
  | true =>
    have a := Computes.var C (args3 i b x)
    have z := Computes.zero C (args3 i b x)
    have k := (a 0).eq z
    have p := ((a 1).binary (a 2) Primrec₂.natPair).binary (a 0) Search.pickPrim
    apply ((p.eq z).iff ((k.and ((a 1).eq z)).or (k.neg.and ((a 2).eq z)))).valid
    intro y
    by_cases h : y 0 = 0 <;> simp [Search.pickValue, h]

def mixed (B X : C.Real) (n : C.Num) : Prop :=
  C.joined B X (C.unary mixPr n)


end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
