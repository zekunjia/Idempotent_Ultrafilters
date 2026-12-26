module

public import Idempotent_Ultrafilters.FcProgramSchemes
public import Idempotent_Ultrafilters.FcProgramCompact

/-! # Closed equational presentations and finite derivability -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Programs

open Henkin
open PRCode (Vocabulary)

variable {n : ℕ} {C : Chain .elementary} {V : Vocabulary}
noncomputable section

def ctx : ℕ → Ctx
  | 0 => []
  | n+1 => N::ctx n

def params : (n : ℕ) → Fin n → Term (ctx n) N
  | 0 => Fin.elim0
  | n+1 => Fin.cons (.var .here) (fun i => (params n i).wk)

def close : {n : ℕ} → Form (ctx n) → Form []
  | 0,p => p
  | _+1,p => close (.all N p)

theorem close_holds (p : Form (ctx n)) (g : ∀ e : Env (ctx n), p.holds e) :
    (close p).holds emptyEnv := by
  induction n with
  | zero => exact g emptyEnv
  | succ k ih =>
    rw [close]
    exact ih _ fun e a => g (push (t := N) a e)

theorem from_close (e : Assignment C.tower []) (p : Form (ctx n)) (g : C.Holds e (close p))
    (x : Fin n → C.Num) : ∃ d : Assignment C.tower (ctx n),
      C.Holds d p ∧ ∀ i, C.val d (params n i) = x i := by
  induction n with
  | zero => exact ⟨e,g,fun i => nomatch i⟩
  | succ k ih =>
    obtain ⟨d,a,b⟩ := ih (.all N p) g (Fin.tail x)
    obtain ⟨z,hz⟩ := embed_surjective C N (x 0)
    refine ⟨Assignment.cons z d,Chain.holds_all.mp a z,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hz
    | succ i =>
      exact (Chain.val_wk (C := C) (e := d) (params k i) z).trans (b i)

def equation (V : Vocabulary) (r : Rule n) : Form [] :=
  close (n := n) (.eq (lhs (terms _) r (params n)) (rhs V (terms _) r (params n)))

/-- An alias merely connects an existing unary or binary symbol to its
single selected program. No comparison of arbitrary programs is a rule. -/
def Scheme (V : Vocabulary) (q : Form []) : Prop :=
  ∃ n, ∃ r : Rule n, q = equation V r

theorem Scheme.sound {q : Form []} (hq : Scheme V q) : q.holds emptyEnv := by
  obtain ⟨n,r,rfl⟩ := hq
  apply close_holds
  intro e
  rw [Form.holds,(eval_maps e).lhs,(eval_maps e).rhs]
  exact standard_rule ..

theorem valid_of_holds (e : Assignment C.tower [])
    (h : ∀ q, Scheme V q → C.Holds e q) : Valid V (ops C) := by
  intro n r x
  obtain ⟨d,a,b⟩ := from_close e (n := n)
    (.eq (lhs (terms _) r (params n)) (rhs V (terms _) r (params n)))
    (h _ ⟨n,r,rfl⟩) x
  rw [Chain.holds_eq,(val_maps C d).lhs,(val_maps C d).rhs] at a
  simpa only [b] using a

/-- Every actual derivation uses only finitely many program definitions
and finitely many aliases, even when the available scheme is infinite. -/
def Proves (V : Vocabulary) (p : Form []) :=
  ∃ H : List (Form []), (∀ q ∈ H, Scheme V q) ∧ BasicProof H p

theorem complete {p : Form []} (h : ∀ (C : Chain .elementary) (e : Assignment C.tower []),
    Valid V (ops C) → C.Holds e p) : Proves V p :=
  Background.complete fun C e g => h C e (valid_of_holds e g)

end
end Idempotent_Ultrafilters.Higher.Fc.Programs
