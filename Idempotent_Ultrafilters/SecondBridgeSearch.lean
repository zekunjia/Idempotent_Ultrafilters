module

public import Idempotent_Ultrafilters.SecondBridgeTerms
import all Idempotent_Ultrafilters.SecondSentences

/-! # Search with two independently read finite lists in the object language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda.Henkin PRCode Sentence

noncomputable def testList (r : Option Term) (t : Term) (b : Bool) : Form :=
  let l := single (part b) (shift t)
  let i := Term.var 0
  let use := read (r.map shift) (double entry l i)
  let inside := (Form.eq (double sub (single history.length l) i) .zero).neg
  (inside.imp (if b then use else use.neg)).all

noncomputable def accepts (r : Option Term) (e x : Term) : Form :=
  let u := pair (shift (double toDiag e x)) (.var 0)
  let out := Term.un Frame.output_pr u
  let done := (Form.eq (.un Frame.stopped_pr u) .zero).neg
  let check := testList (r.map shift) out
  (done.both ((check true).both (check false))).ex

variable {S : System} {M : Model S.Num} (h : Sound S M)
  (v : List S.Num) (Y : Set S.Num) (w : List (Set S.Num)) (r : Option Term)
include h

theorem Sound.holds_list (t : Term) (b : Bool) :
    (testList r t b).holds S v (Y::w) ↔
      let l := M.unary (part b) (t.eval S v)
      ∀ i, M.Lt i (M.length history l) →
        if b then M.entry l i ∈ view S v Y r else M.entry l i ∉ view S v Y r := by
  cases b <;>
    simp only [testList,Form.holds_all,Form.holds_imp,Form.holds,holds_read,h.double_eval,
      h.single_eval,view_shift,eval_shift,Term.eval,h.zero,Bool.false_eq_true,ite_false,ite_true] <;> rfl

theorem Sound.holds_accepts (e x : Term) :
    (accepts r e x).holds S v (Y::w) ↔
      search S M (view S v Y r) (e.eval S v) (x.eval S v) := by
  rw [accepts,Form.holds,search]
  refine exists_congr fun i => ?_
  simp only [Form.holds,h.holds_list,Sentence.pair,Term.eval,eval_shift,h.double_eval,view_shift,
    Bool.false_eq_true,ite_false,ite_true]
  rfl

end Idempotent_Ultrafilters.Higher.Second.Bridge
