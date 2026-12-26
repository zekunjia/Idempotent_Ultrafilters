module

public import Idempotent_Ultrafilters.SecondSyntax
public import Idempotent_Ultrafilters.SecondTables

/-! # Sentences for compositional tables, jump towers and numerical tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin Internal

namespace Sentence

def pair (x y : Term) : Term := .bin Primrec₂.natPair x y

def numeral : ℕ → Term
  | 0 => .zero
  | n+1 => .succ (numeral n)

def tableAt (p s : Term) : Form :=
  .mem (pair p (.bin SatLang.clip_pr p s)) 0

def put (s i m : Term) : Term := .bin Frame.writePr (pair s i) m

def value (s t : Term) : Term := .bin SatLang.termVal_pr s t

end Sentence

open Sentence

/-- Set indices 0 and 1 denote the table and the oracle, respectively.
Each conjunct quantifies its own list of number variables. -/
def table : Form :=
  let x := Term.var 2
  let y := Term.var 1
  let z := Term.var 0
  let tag := fun i => tableAt (pair (numeral i) (pair x y)) z
  let eqn := (tag 0).iff (.eq (value z x) (value z y))
  let less := (tag 1).iff (.neg (.eq (.bin Primrec.nat_sub (value z y) (value z x)) .zero))
  let pred := ((Form.eq x (numeral 2)).or
    (.eq (.bin Primrec.nat_sub (numeral 6) x) .zero)).imp
      ((tableAt (pair x y) z).iff (.mem (value z y) 1))
  let neg := (tableAt (pair (numeral 3) y) z).iff (tableAt y z).neg
  let both := (tag 4).iff ((tableAt x z).both (tableAt y z))
  let quant := (tag 5).iff (.ex (tableAt x (put y (.var 3) z)))
  eqn.all.all.all.both (less.all.all.all.both (pred.all.all.all.both
    (neg.all.all.both (both.all.all.all.both quant.all.all.all))))

def truth : Form := table.setEx.setAll

theorem holds_table (S : System) (B T : Set S.Num) :
    table.holds S [] [T,B] ↔ S.Table B T := by
  simp only [table, Form.holds, Form.holds_all, Form.holds_iff, Form.holds_imp, Form.holds_or]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨a,b,c,d,e,f⟩
  · intro h
    exact ⟨h.eqn,h.less,h.pred,h.neg,h.both,h.quant⟩

theorem holds_truth (S : System) : truth.holds S [] [] ↔ S.Truth := by
  simp only [truth, Form.holds_setAll, Form.holds, holds_table, System.Truth]

/-- Move the free number slots across one number binder. -/
def Sentence.shift : Term → Term
  | .zero => .zero
  | .var i => .var (i+1)
  | .succ t => .succ (shift t)
  | .un h t => .un h (shift t)
  | .bin h t u => .bin h (shift t) (shift u)

private theorem eval_shift (S : System) (v : List S.Num) (x : S.Num) (p : Term) :
    (shift p).eval S (x::v) = p.eval S v := by
  induction p <;> simp_all only [shift,Term.eval,List.getElem?_cons_succ]

/-- Compile an oracle program to a formula consulting column r of set 0.
An existential extends the input assignment by pairing with its witness. -/
def oracle : Jump.Formula → Term → Term → Form
  | .zero, _, z => .eq z .zero
  | .read, r, z => .mem (pair r z) 0
  | .neg p, r, z => .neg (oracle p r z)
  | .both p q, r, z => .both (oracle p r z) (oracle q r z)
  | .ex p, r, z => .ex (oracle p (shift r) (pair (shift z) (.var 0)))
  | .pre _ h p, r, z => oracle p r (.un h z)

theorem holds_oracle (S : System) (v : List S.Num) (T B : Set S.Num)
    (p : Jump.Formula) (r z : Term) :
    (oracle p r z).holds S v [T,B] ↔
      S.oracle {i | S.pair (r.eval S v) i ∈ T} p (z.eval S v) := by
  induction p generalizing v r z with
  | zero | read => rfl
  | neg p ih => exact not_congr (ih _ _ _)
  | both p q ih jh => exact and_congr (ih _ _ _) (jh _ _ _)
  | pre f h p ih => exact ih _ _ (.un h z)
  | ex p ih =>
    rw [oracle, Form.holds, System.oracle]
    apply exists_congr
    intro m
    rw [ih, eval_shift]
    simp only [pair, Term.eval, eval_shift]
    rfl

def tower : Form :=
  let r := Term.var 1
  let z := Term.var 0
  let base := (Form.mem (pair .zero z) 0).iff (.mem z 1)
  let step := (Form.mem (pair (.succ r) z) 0).iff (oracle Jump.Verification.step r z)
  base.all.both step.all.all

def omega : Form := tower.setEx.setAll

theorem holds_tower (S : System) (B T : Set S.Num) :
    tower.holds S [] [T,B] ↔ S.Tower B T := by
  simp only [tower, Form.holds, Form.holds_all, Form.holds_iff, holds_oracle]
  rfl

theorem holds_omega (S : System) : omega.holds S [] [] ↔ S.OJ := by
  simp only [omega, Form.holds_setAll, Form.holds, holds_tower, System.OJ]

/-- Four slots, in the order of their universal binders. Larger variable
indices are replaced by a literal zero, independently of the environment. -/
def testTerm : Lambda.Pure → Term
  | .var i => FiniteTest.args .zero (.var 3) (.var 2) (.var 1) (.var 0) i
  | .zero => .zero
  | .succ p => .succ (testTerm p)
  | .prim h p => .un h (testTerm p)
  | .bin h p q => .bin h (testTerm p) (testTerm q)

theorem eval_testTerm (S : System) (a b c d : S.Num) (p : Lambda.Pure) :
    (testTerm p).eval S [d,c,b,a] =
      S.carrier.calc (FiniteTest.args S.zero a b c d) p := by
  induction p with
  | var i =>
    match i with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  | zero => rfl
  | succ _ ih => exact congrArg S.succ ih
  | prim h _ ih => exact congrArg (S.un h) ih
  | bin h _ _ ih jh => exact congrArg₂ (S.bin h) ih jh

def test (p : FiniteTest) : Form :=
  let atom := fun x y => Form.eq (testTerm x) (testTerm y)
  let bot := Form.neg (.eq .zero .zero)
  (FiniteTest.matrix atom bot Form.imp Form.both p).all.all.all.all

theorem holds_test (S : System) (p : FiniteTest) :
    (test p).holds S [] [] ↔ FiniteTest.Valid S.carrier p := by
  simp only [test, Form.holds_all, FiniteTest.Valid]
  refine forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun c => forall_congr' fun d => ?_
  apply FiniteTest.matrix_correct (fun q : Form => q.holds S [d,c,b,a] [])
  · intro x y
    rw [Form.holds,eval_testTerm,eval_testTerm]
    rfl
  · exact fun h => h rfl
  · exact Form.holds_imp _ _ _
  · exact fun _ _ => Iff.rfl

end Idempotent_Ultrafilters.Higher.Second
