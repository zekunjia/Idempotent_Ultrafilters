module

public import Idempotent_Ultrafilters.NumericalCarrier

/-!
# Numerical tests with four universally closed slots

The test language is shared with the transfer calculus. Here its semantics
uses only the operations of the carrier, without any equation schema.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

abbrev FiniteTest := Frame.RelFormula

namespace FiniteTest

def args {α : Type} (z a b c d : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _+4 => z

theorem args_map {α β : Type} (f : α → β) (z a b c d : α) :
    (fun i => f (args z a b c d i)) = args (f z) (f a) (f b) (f c) (f d) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

def withValues {α : Type} (eval : Pure → α) : FiniteTest → Prop
  | .eq p q => eval p = eval q
  | .neg p => ¬ withValues eval p
  | .and p q => withValues eval p ∧ withValues eval q
  | .or p q => withValues eval p ∨ withValues eval q
  | .imp p q => withValues eval p → withValues eval q
  | .iff p q => withValues eval p ↔ withValues eval q

abbrev holds (C : Carrier) (x : ℕ → C.Num) : FiniteTest → Prop :=
  withValues (C.calc x)

def Valid (C : Carrier) (p : FiniteTest) :=
  ∀ a b c d, holds C (args C.zero a b c d) p

def Standard (p : FiniteTest) := ∀ a b c d, p.val (args 0 a b c d)

theorem valid_lift {α : Type} {C : Carrier} {j : α → C.Num}
    (h : Function.Surjective j) (p : FiniteTest) :
    Valid C p ↔ ∀ a b c d, holds C (args C.zero (j a) (j b) (j c) (j d)) p := by
  unfold Valid
  rw [h.forall]
  refine forall_congr' fun _ => ?_
  rw [h.forall]
  refine forall_congr' fun _ => ?_
  rw [h.forall]
  exact forall_congr' fun _ => h.forall

theorem withValues_val (x : ℕ → ℕ) (p : FiniteTest) :
    withValues (fun q => q.val x) p ↔ p.val x := by
  induction p <;> simp_all only [withValues,Frame.RelFormula.val]

/-- Compile a matrix over an arbitrary formula syntax, using only implication,
falsity and conjunction in addition to the equations. -/
def matrix {α : Type} (atom : Pure → Pure → α) (bot : α)
    (imp conj : α → α → α) : FiniteTest → α
  | .eq p q => atom p q
  | .neg p => imp (matrix atom bot imp conj p) bot
  | .and p q => conj (matrix atom bot imp conj p) (matrix atom bot imp conj q)
  | .or p q => imp (imp (matrix atom bot imp conj p) bot) (matrix atom bot imp conj q)
  | .imp p q => imp (matrix atom bot imp conj p) (matrix atom bot imp conj q)
  | .iff p q =>
    let u := matrix atom bot imp conj p
    let v := matrix atom bot imp conj q
    conj (imp u v) (imp v u)

theorem matrix_correct {α β : Type} {atom : Pure → Pure → α} {bot : α}
    {imp conj : α → α → α} (test : α → Prop) (eval : Pure → β)
    (eq : ∀ p q, test (atom p q) ↔ eval p = eval q)
    (f : ¬ test bot)
    (i : ∀ p q, test (imp p q) ↔ (test p → test q))
    (a : ∀ p q, test (conj p q) ↔ test p ∧ test q) (p : FiniteTest) :
    test (matrix atom bot imp conj p) ↔ withValues eval p := by
  induction p <;> simp_all only [matrix,withValues] <;> tauto

end FiniteTest

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
