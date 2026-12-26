module

public import Idempotent_Ultrafilters.FcElementaryInduction
public import Idempotent_Ultrafilters.FcSatSyntax

/-! # One truth query for existential projection in the elementary calculus

Only two clauses of compositional satisfaction are needed. A single
number-theoretic equation accounts for the encoding of its arguments.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.SmallSearch

open Ty Term SatSyntax Internal

variable {Γ : Ctx} {H : List (Form Γ)}

def payload : ℕ :=
  let i := SatLang.var 1
  let j := SatLang.var 0
  let s := SatLang.add i j
  SatLang.add (SatLang.mul s s) i

def initial (a : Term Γ N) := write (.num 0) (.num 1) a
def slots (a b : Term Γ N) := write (initial a) (.num 0) b
def query (n : ℕ) : Term Γ N := pair (.num 2) (.num n)
def existsQuery (n : ℕ) : Term Γ N := pair (.num 5) (pair (.num 0) (query n))

def conversionAt (n : ℕ) : Form Γ :=
  let i : Term (N::N::Γ) N := .var (.there .here)
  let j : Term (N::N::Γ) N := .var .here
  .all N (.all N (.eq (value (slots i j) (.num n)) (cell i j)))

def conversion : Form Γ := conversionAt payload

private theorem atom {f t : Var Γ R}
    (d : BasicProof H (satisfies (.var f) (.var t)))
    (n : ℕ) (z : Term Γ N) :
    BasicProof H ((check (.var t) (query n) z).iff
      (isZero ((Term.var f).atNum (value z (.num n))))) := by
  have e : BasicProof H (.imp (predTag (.num 2)) ((check (.var t) (query n) z).iff
      (isZero ((Term.var f).atNum (value z (.num n)))))) :=
    (((d.right.right.right.left).spec (.num 2)).spec (.num n)).spec z
  exact .mp e (.intro (explode (.mp first (.refl (.num 2)))))

private theorem quantified {f t : Var Γ R}
    (d : BasicProof H (satisfies (.var f) (.var t))) (n : ℕ) (i : Var Γ N) :
    BasicProof H ((check (.var t) (existsQuery n) (initial (.var i))).iff
      (.ex N (check (.var (.there t)) (query n) (slots (.var (.there i)) (.var .here))))) :=
  (((d.right.right.right.right.right.right).spec (.num 0)).spec (query n)).spec (initial (.var i))

theorem from_check {x : Term (N::Γ) R} {p s : Term (N::Γ) N} {q : Form (N::Γ)}
    (hx : Numeric x) (hp : Numeric p) (hs : Numeric s)
    (h : BasicProof (up H N) ((check x p s).iff q)) : HasCode H q := by
  have a : Numeric (x.atNum (pair p (test₂ _ SatLang.clip_pr p s))) :=
    .app hx (.app (.app .prim hp) (.app (.app .prim hp) hs))
  exact from_test a.bracket h

theorem project_from_table {f t : Var Γ R} {n : ℕ}
    (c : BasicProof H (conversionAt n))
    (d : BasicProof H (satisfies (.var f) (.var t))) :
    HasCode H (project (.var f)) := by
  let i : Term (N::Γ) N := .var .here
  let j : Term (N::N::Γ) N := .var .here
  let x : Term (N::Γ) R := .var (.there t)
  let a : Term (N::N::Γ) R := .var (.there (.there f))
  let z := slots i.wk j
  let code := value z (.num n)
  let L := up (up H N) N
  have test : BasicProof L ((check x.wk (query n) z).iff (isZero (a.atNum code))) :=
    atom (f := .there (.there f)) (t := .there (.there t)) ((d.wk N).wk N) n z
  have sub : BasicProof L (.eq code (cell i.wk j)) := c.atNew.atNew
  have r : BasicProof L ((check x.wk (query n) z).iff (isZero (a.atNum (cell i.wk j)))) :=
    test.chain (zero_congr (sub.arg (n := 0) (t := N) a))
  have body : BasicProof (up H N) ((check x (existsQuery n) (initial i)).iff
      (.ex N (check x.wk (query n) z))) :=
    quantified (f := .there f) (t := .there t) (d.wk N) n .here
  have eq : BasicProof (up H N) ((check x (existsQuery n) (initial i)).iff (project (.var f))) :=
    body.chain (Proof.exIff r)
  have num (n : ℕ) : Numeric (Γ := N::Γ) (.num n) := .num n
  have bin {s t : Term (N::Γ) N} (a : Numeric s) (b : Numeric t) : Numeric (pair s t) :=
    .app (.app .prim a) b
  have q : Numeric (Γ := N::Γ) (existsQuery n) := bin (num 5) (bin (num 0) (bin (num 2) (num n)))
  have ix : Numeric (initial i) := .app (.app .prim (bin (num 0) (num 1))) (.var _)
  exact from_check (.var _) q ix eq

def tables : Form Γ :=
  .all R (.ex R (satisfies (.var (.there .here)) (.var .here)))

theorem projection_of_tables (c : BasicProof H conversion) (h : BasicProof H tables) :
    BasicProof H projection := by
  apply Proof.gen
  apply Proof.obtain h.atNew
  rw [shift]
  exact project_from_table (n := payload) (f := .there .here) (t := .here) ((c.wk R).wk R).add first

theorem truth_comprehension (eq : Compares H) (pos : BasicProof H positions)
    (c : BasicProof H conversion) (t : BasicProof H tables)
    {p : Form (N::Γ)} (hp : Elementary p) : BasicProof H (comprehension p) :=
  arithmetic_comprehension eq pos (projection_of_tables c t) hp

theorem truth_induction (eq : Compares H) (pos : BasicProof H positions)
    (c : BasicProof H conversion) (t : BasicProof H tables)
    {p : Form (N::Γ)} (hp : Elementary p) : BasicProof H (inductionScheme p) :=
  arithmetic_induction eq pos (projection_of_tables c t) hp

end Idempotent_Ultrafilters.Higher.Fc.SmallSearch
