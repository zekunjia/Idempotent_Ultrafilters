module

public import Idempotent_Ultrafilters.PrimaryExtra

/-!
# Simultaneous numerical substitution and parameter recoding

In a recursion step both fresh variables are kept. A parameter access
can also be redirected, for example to a fixed column of a joint table.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Primary.Term

def under (σ : ℕ → Term) : ℕ → Term
  | 0 => arg 0
  | n+1 => (σ n).rename Nat.succ

def substitute (p : Term → Term) (σ : ℕ → Term) : Term → Term
  | zero => zero
  | succ t => succ (t.substitute p σ)
  | arg i => σ i
  | input t => input (t.substitute p σ)
  | param t => p (t.substitute p σ)
  | pair t u => pair (t.substitute p σ) (u.substitute p σ)
  | iter a b n => iter (a.substitute p σ)
      (b.substitute p (under (under σ))) (n.substitute p σ)

/-- The new assignment supplies all the original values as evaluations
of terms. -/
def Supplies (x : ℕ → Bool) (B : ℕ → ℕ) (σ : ℕ → Term) (v w : List ℕ) :=
  ∀ i, (σ i).eval x B w = v.getD i 0

variable {x : ℕ → Bool} {B C : ℕ → ℕ} {σ : ℕ → Term} {v w : List ℕ}

theorem Supplies.under_var (h : Supplies x B σ v w) (n : ℕ) :
    Supplies x B (under σ) (n :: v) (n :: w) := by
  rintro (_|i)
  · rfl
  · exact ((σ i).eval_rename x B
      (show Embeds Nat.succ w (n::w) from fun _ => rfl)).trans (h i)

theorem eval_substitute (t : Term) {p : Term → Term}
    (a : ∀ t v, (p t).eval x C v = B (t.eval x C v)) (h : Supplies x C σ v w) :
    (t.substitute p σ).eval x C w = t.eval x B v := by
  induction t generalizing σ v w with
  | zero => rfl
  | arg i => exact h i
  | succ t ih | input t ih => simp only [substitute, eval, ih h]
  | param t ih => rw [substitute, a, ih h, eval]
  | pair t u ht hu => simp only [substitute, eval, ht h, hu h]
  | iter b s n hb hs hn =>
    rw [substitute,eval,eval,hb h,hn h]
    have e (i y : ℕ) := hs ((h.under_var y).under_var i)
    simp only [e]

theorem query_substitute (t : Term) (h : Supplies x B σ v w) :
    (t.substitute param (under σ)).query x B w = t.query x B v := by
  funext i
  rw [query,query,t.eval_substitute (fun _ _ => rfl) (h.under_var i)]

end Idempotent_Ultrafilters.Primary.Term
