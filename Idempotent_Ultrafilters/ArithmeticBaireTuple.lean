module

public import Idempotent_Ultrafilters.ArithmeticBairePair

/-! # A single set of tracks for any finite tuple of numerical variables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

def slots (k : ℕ) (Δ : Ctx) := N::(List.replicate k N ++ Δ)

def reduce : (k : ℕ) → Form (slots k Γ) → Form (N::Γ)
  | 0,p => p
  | k+1,p => reduce k (p.subst (merge (Γ := List.replicate k N ++ Γ)))

variable {k : ℕ}

theorem reduced (p : Form (slots k Γ)) (a : Arithmetic p) : Arithmetic (reduce k p) := by
  induction k with
  | zero => exact a
  | succ k ih => exact ih _ (a.subst merge_ar)

variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool}
  (v : C.Framed idx) (e : Assignment C.tower Γ)


noncomputable def supply : (n : ℕ) → C.Num → (Fin n → C.Num) →
    Assignment C.tower (slots n Γ)
  | 0,i,_ => Assignment.cons (repr C i) e
  | n+1,i,x => Assignment.cons (repr C i) (supply n (x 0) (fun k => x k.succ))

noncomputable def index : (n : ℕ) → C.Num → (Fin n → C.Num) → C.Num
  | 0,i,_ => i
  | n+1,i,x => index n (v.model.pair i (x 0)) (fun k => x k.succ)

include v in
theorem holds_reduced (p : Form (slots k Γ)) (i : C.Num) (x : Fin k → C.Num) :
    C.Holds (Assignment.cons (repr C (index v k i x)) e) (reduce k p) ↔
      C.Holds (supply e k i x) p := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    refine (ih (p.subst (merge (Γ := List.replicate k N ++ Γ))) (v.model.pair i (x 0))
      (fun j => x j.succ)).trans ?_
    cases k with
    | zero => exact merged v e i (x 0) p
    | succ k =>
      exact merged v (supply e k (x (Fin.succ 0)) (fun j => x j.succ.succ)) i (x 0) p

theorem tuple_codes (p : Form (slots k (R::Γ))) (a : Arithmetic p) (l : ∀ σ ∈ Γ, Small σ) :
    Derived projection (close (statement (reduce k p))) :=
  fixed_codes (reduced p a) l

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
