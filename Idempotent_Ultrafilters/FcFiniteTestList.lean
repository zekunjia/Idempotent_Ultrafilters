module

public import Idempotent_Ultrafilters.FcFiniteTests
public import Idempotent_Ultrafilters.LambdaFiniteTests

/-! # A single closed sentence for a finite list of numerical tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.FiniteTest

def conjunction {α β : Type} (ofTest : α → β) (both : β → β → β) (top : β)
    (l : List α) : β :=
  l.foldr (fun p q => both (ofTest p) q) top

theorem conjunction_iff {α β : Type} {ofTest : α → β} {both : β → β → β} {top : β}
    {s : β → Prop} {v : α → Prop} (right : s top)
    (conj : ∀ p q, s (both p q) ↔ s p ∧ s q) (each : ∀ p, s (ofTest p) ↔ v p)
    (l : List α) : s (conjunction ofTest both top l) ↔ ∀ p ∈ l, v p := by
  induction l with
  | nil => exact ⟨fun _ => List.forall_mem_nil _,fun _ => right⟩
  | cons p l ih =>
    rw [List.forall_mem_cons]
    exact (conj (ofTest p) (conjunction ofTest both top l)).trans (and_congr (each p) ih)

def fcList := conjunction fc Fc.Form.and (.imp .bot .bot)
def lambdaList := conjunction lambdaForm Form.and (.imp .bot .bot)

theorem standard_fcList (l : List FiniteTest) (e : Fc.Env []) :
    (fcList l).holds e ↔ ∀ p ∈ l, Standard p :=
  conjunction_iff (s := fun p : Fc.Form [] => p.holds e) (ofTest := fc)
    (top := .imp .bot .bot) (both := .and) id (fun _ _ => Iff.rfl)
    (fun p => standard_fc p e) l

theorem standard_lambdaList (l : List FiniteTest) :
    (lambdaList l).holds () ↔ ∀ p ∈ l, Standard p :=
  conjunction_iff (s := fun p : Form [] => p.holds ()) (ofTest := lambdaForm)
    (top := .imp .bot .bot) (both := .and) id (fun _ _ => Iff.rfl) standard_lambda l

theorem holds_fcList {rules : Fc.ArithmeticRules} (C : Fc.Henkin.Chain rules)
    (l : List FiniteTest) :
    C.Holds C.emptyAssignment (fcList l) ↔ ∀ p ∈ l, Valid C.carrier p :=
  conjunction_iff (s := C.Holds C.emptyAssignment) (ofTest := fc)
    (top := .imp .bot .bot) (both := .and) (Fc.Henkin.Chain.holds_imp.mpr id)
    (fun _ _ => Fc.Henkin.Chain.holds_and) (holds_fc C) l

theorem holds_lambdaList {rules : ArithmeticRules} (C : Chain rules) (l : List FiniteTest) :
    C.Holds C.emptyAssignment (lambdaList l) ↔ ∀ p ∈ l, Valid C.frameCarrier p :=
  conjunction_iff (s := C.Holds C.emptyAssignment) (ofTest := lambdaForm)
    (top := .imp .bot .bot) (both := .and) (Chain.holds_imp.mpr id)
    (fun _ _ => Chain.holds_and) (holds_lambda C) l

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.FiniteTest
