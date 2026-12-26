module

public import Idempotent_Ultrafilters.SecondSyntax

/-! # Single-witness induction and complementary comprehension in the object language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

namespace Scheme

/-- Slot zero is the bound existential witness, slot one is the tested number.
Further numerical slots and all set slots are parameters. -/
def slot (x : Term) (n : ℕ) : ℕ → Term
  | 0 => .var 0
  | 1 => x
  | i+2 => .var (i+1+n)

def change (x : Term) (n : ℕ) : Term → Term
  | .var i => slot x n i
  | .zero => .zero
  | .succ p => .succ (change x n p)
  | .un h p => .un h (change x n p)
  | .bin h p q => .bin h (change x n p) (change x n q)

/-- Only applied to matrices. The last two cases are unreachable there. -/
def useAt (x : Term) (n m : ℕ) : Form → Form
  | .eq p q => .eq (change x n p) (change x n q)
  | .mem p i => .mem (change x n p) (i+m)
  | .neg p => .neg (useAt x n m p)
  | .both p q => .both (useAt x n m p) (useAt x n m q)
  | p => p

def induction (p : Form) : Form :=
  let b := (useAt .zero 0 0 p).ex
  let s := (p.ex.imp (useAt (.succ (.var 1)) 1 0 p).ex).all
  (b.both s).imp p.ex.all

def delta (p q : Form) : Form :=
  let c := (p.ex.iff q.ex.neg).all
  let d := ((Form.mem (.var 0) 0).iff (useAt (.var 1) 1 1 p).ex).all.setEx
  c.imp d

def nonzero : Form := (Form.eq (.succ (.var 0)) .zero).neg.all

inductive Axiom : Form → Prop where
  | succ : Axiom nonzero
  | ind {p} : Matrix p → Axiom (induction p)
  | comp {p q} : Matrix p → Matrix q → Axiom (delta p q)

end Scheme

end Idempotent_Ultrafilters.Higher.Second
