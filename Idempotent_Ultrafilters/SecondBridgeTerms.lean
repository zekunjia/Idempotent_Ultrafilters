module

public import Idempotent_Ultrafilters.SecondBridgeLists
import all Idempotent_Ultrafilters.SecondSentences

/-! # Program names and oracle arguments of the list test -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda.Henkin PRCode Programs Sentence

variable {S : System} {M : Model S.Num} (h : Sound S M)

noncomputable def single (p : PRCode 1) (t : Term) :=
  (terms names).app p (v1 t)

noncomputable def double (p : PRCode 2) (s t : Term) :=
  (terms names).app p (v2 s t)

include h in
theorem Sound.single_eval (v : List S.Num) (p : PRCode 1) (t : Term) :
    (single p t).eval S v = M.unary p (t.eval S v) := by
  rw [single,(eval_maps names S v).app,h.calls]
  apply congrArg (M.run p)
  funext i; fin_cases i; rfl

include h in
theorem Sound.double_eval (v : List S.Num) (p : PRCode 2) (s t : Term) :
    (double p s t).eval S v = M.binary p (s.eval S v) (t.eval S v) := by
  rw [double,(eval_maps names S v).app,h.calls]
  apply congrArg (M.run p)
  funext i; fin_cases i <;> rfl

/-- With no selector, consult the oracle itself. With a selector,
consult that column of the given set. -/
def read : Option Term → Term → Form
  | none, t => .mem t 0
  | some r, t => .mem (pair r t) 0

def view (S : System) (v : List S.Num) (Y : Set S.Num) : Option Term → Set S.Num
  | none => Y
  | some r => {i | S.pair (r.eval S v) i ∈ Y}

theorem holds_read (S : System) (v : List S.Num) (Y : Set S.Num) (w : List (Set S.Num))
    (r : Option Term) (x : Term) :
    (read r x).holds S v (Y::w) ↔ x.eval S v ∈ view S v Y r := by
  cases r <;> rfl

theorem view_shift (S : System) (v : List S.Num) (Y : Set S.Num) (r : Option Term) (i : S.Num) :
    view S (i::v) Y (r.map shift) = view S v Y r := by
  cases r with
  | none => rfl
  | some a => simp only [view,Option.map,eval_shift]

end Idempotent_Ultrafilters.Higher.Second.Bridge
