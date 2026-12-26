module

public import Idempotent_Ultrafilters.FcElementarySat
public import Idempotent_Ultrafilters.FcElementaryComparison

/-!
# A finite set of constructor equations suffices for arithmetic comprehension

Variable lookup, evaluation at addition and multiplication, and the
two relevant assignment slots suffice. No induction on a syntax code,
and no general inference from true numerical identities, is used.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.SmallSearch

open Ty Term SatSyntax Internal

variable {Γ : Ctx} {H : List (Form Γ)}

def readSlot (s : Term Γ N) (i : ℕ) := test₂ _ SatLang.read_pr s (.num i)

def variableAt (i : ℕ) : Form Γ :=
  let s : Term (N::Γ) N := .var .here
  .all N (.eq (value s (.num (SatLang.var i))) (readSlot s i))

def additionAt (a b : ℕ) : Form Γ :=
  let s : Term (N::Γ) N := .var .here
  .all N (.eq (value s (.num (SatLang.add a b)))
    (add (value s (.num a)) (value s (.num b))))

def multiplyAt (a b : ℕ) : Form Γ :=
  let s : Term (N::Γ) N := .var .here
  .all N (.eq (value s (.num (SatLang.mul a b)))
    (mul (value s (.num a)) (value s (.num b))))

def updateAt (i : ℕ) : Form Γ :=
  let s : Term (N::N::Γ) N := .var (.there .here)
  let x : Term (N::N::Γ) N := .var .here
  .all N (.all N (.eq (readSlot (write s (.num i) x) i) x))

def preserve : Form Γ :=
  let s : Term (N::N::Γ) N := .var (.there .here)
  let x : Term (N::N::Γ) N := .var .here
  .all N (.all N (.eq (readSlot (write s (.num 0) x) 1) (readSlot s 1)))

def coding : Form Γ :=
  let i := SatLang.var 1
  let j := SatLang.var 0
  let s := SatLang.add i j
  .and (variableAt 1) <| .and (variableAt 0) <| .and (additionAt i j) <|
  .and (multiplyAt s s) <| .and (additionAt (SatLang.mul s s) i) <|
  .and (updateAt 1) <| .and (updateAt 0) preserve

private theorem read_update (i : ℕ) (d : BasicProof H (updateAt i))
    (s x : Term Γ N) : BasicProof H (.eq (readSlot (write s (.num i) x) i) x) := by
  have e : BasicProof H (.eq (readSlot (write (s.wk.subst (plug x)) (.num i) x) i) x) :=
    (d.spec s).spec x
  rwa [Term.drop_wk] at e

private theorem read_other (d : BasicProof H preserve) (s x : Term Γ N) :
    BasicProof H (.eq (readSlot (write s (.num 0) x) 1) (readSlot s 1)) := by
  have e : BasicProof H (.eq (readSlot (write (s.wk.subst (plug x)) (.num 0) x) 1)
      (readSlot (s.wk.subst (plug x)) 1)) := (d.spec s).spec x
  rwa [Term.drop_wk] at e

theorem evaluate_vars (d : BasicProof H coding) (a b : Term Γ N) :
    BasicProof H (.and (.eq (value (slots a b) (.num (SatLang.var 1))) a)
      (.eq (value (slots a b) (.num (SatLang.var 0))) b)) := by
  have u : BasicProof H (.and (updateAt 1) (.and (updateAt 0) preserve)) :=
    d.right.right.right.right.right
  have e : BasicProof H (.eq (readSlot (slots a b) 1) a) :=
    (read_other u.right.right (initial a) b).trans (read_update 1 u.left (.num 0) a)
  have f := read_update 0 u.right.left (initial a) b
  exact .conj ((d.left.spec (slots a b)).trans e) ((d.right.left.spec (slots a b)).trans f)

theorem arithmetic_value (d : BasicProof H coding) (a b : Term Γ N) :
    BasicProof H (.eq (value (slots a b) (.num payload)) (cell a b)) := by
  let i := SatLang.var 1
  let j := SatLang.var 0
  let s := SatLang.add i j
  let x := slots a b
  have g := evaluate_vars d a b
  have e : BasicProof H (.eq (value x (.num s)) (add a b)) :=
    (d.right.right.left.spec x).trans (two_congr (bin Nat.add Primrec.nat_add) g.left g.right)
  have m : BasicProof H (.eq (value x (.num (SatLang.mul s s))) (mul (add a b) (add a b))) :=
    (d.right.right.right.left.spec x).trans (two_congr (bin Nat.mul Primrec.nat_mul) e e)
  exact (d.right.right.right.right.left.spec x).trans
    (two_congr (bin Nat.add Primrec.nat_add) m g.left)

theorem conversion_of_coding (d : BasicProof H coding) : BasicProof H conversion :=
  .gen (.gen (arithmetic_value ((d.wk N).wk N) (.var (.there .here)) (.var .here)))

private theorem compare_from_table {f : Term Γ R} {t : Var Γ R}
    (d : BasicProof H coding) (g : BasicProof H (satisfies f (.var t)))
    {a b : Term (N::Γ) N} (ha : Numeric a) (hb : Numeric b) :
    HasCode H (.eq a b) := by
  let i := SatLang.var 1
  let j := SatLang.var 0
  let p : Term (N::Γ) N := pair (.num 0) (pair (.num i) (.num j))
  let s := slots a b
  have hp : Numeric p :=
    .app (.app .prim (.num _)) (.app (.app .prim (.num _)) (.num _))
  have hw {u v : Term (N::Γ) N} (x : Numeric u) (k : ℕ) (y : Numeric v) :
      Numeric (write u (.num k) v) :=
    .app (.app .prim (.app (.app .prim x) (.num _))) y
  have hs : Numeric s := hw (hw (.num 0) 1 ha) 0 hb
  let x := value s (.num i)
  let y := value s (.num j)
  have law : BasicProof (up H N) ((check (.var (.there t)) p s).iff (.eq x y)) :=
    ((((g.wk N).right.left).spec (.num i)).spec (.num j)).spec s
  have v := evaluate_vars (d.wk N) a b
  have eq : BasicProof (up H N) ((Form.eq x y).iff (.eq a b)) :=
    .conj (.intro (v.left.sym.add.trans (Proof.trans first v.right.add)))
      (.intro (v.left.add.trans (Proof.trans first v.right.sym.add)))
  exact from_check (.var _) hp hs (law.chain eq)

/-- Querying equality of the two variables eliminates any additional
equations for an equality tester when a truth table is available. -/
theorem compares_of_tables (d : BasicProof H coding) (t : BasicProof H tables) :
    Compares H := by
  intro x y hx hy
  let f : Term Γ R := constant 0 (.num 0)
  apply Proof.obtain (t.spec f)
  rw [shift]
  let ρ : Sub Γ (R::Γ) := fun v => .var (.there v)
  have hρ : NumericSub ρ := fun v => .var _
  let g : Term (R::Γ) R := .var .here
  let L := satisfies f.wk g :: up H R
  have sat : BasicProof L (satisfies f.wk g) := first
  exact compare_from_table (t := .here) (d.wk R).add sat
    (hx.substitute hρ.liftN) (hy.substitute hρ.liftN)

/-- The decoding equations for the pairing constructor and the required
evaluation and assignment equations. -/
def elementaryLaws : Form Γ := .and positions coding

theorem coding_valid (e : Env Γ) : (coding (Γ := Γ)).holds e := by
  have v (i : ℕ) : (variableAt i).holds e := fun s => SatLang.termVal_var s i
  have a (i j : ℕ) : (additionAt i j).holds e := fun s => SatLang.termVal_add s i j
  have m (i j : ℕ) : (multiplyAt i j).holds e := fun s => SatLang.termVal_mul s i j
  have u (i : ℕ) : (updateAt i).holds e := by
    intro s x
    change ℕ at s x
    change SatLang.read (SatLang.write (Nat.pair s i).unpair.1 (Nat.pair s i).unpair.2 x) i = x
    simp [SatLang.read_write]
  have b : preserve.holds e := by
    intro s x
    change ℕ at s x
    change SatLang.read (SatLang.write (Nat.pair s 0).unpair.1 (Nat.pair s 0).unpair.2 x) 1 =
      SatLang.read s 1
    simp [SatLang.read_write]
  exact ⟨v 1,v 0,a _ _,m _ _,a _ _,u 1,u 0,b⟩

theorem elementaryLaws_valid (e : Env Γ) : (elementaryLaws (Γ := Γ)).holds e :=
  ⟨positions_valid e,coding_valid e⟩

theorem elementary_comprehension (d : BasicProof H elementaryLaws) (t : BasicProof H tables)
    {p : Form (N::Γ)} (hp : Elementary p) : BasicProof H (comprehension p) :=
  truth_comprehension (compares_of_tables d.right t) d.left
    (conversion_of_coding d.right) t hp

theorem elementary_induction (d : BasicProof H elementaryLaws) (t : BasicProof H tables)
    {p : Form (N::Γ)} (hp : Elementary p) : BasicProof H (inductionScheme p) :=
  truth_induction (compares_of_tables d.right t) d.left
    (conversion_of_coding d.right) t hp

theorem comprehension_iff (p : Form (N::Γ)) (e : Env Γ) :
    (comprehension p).holds e ↔ ∃ x : recursiveReals.Real,
      (∀ i, x.val i ≤ 1) ∧ ∀ i : ℕ, x.val i = 0 ↔ p.holds (push (t := N) i e) := by
  refine exists_congr fun x => and_congr (forall_congr' fun i => ?_)
    (forall_congr' fun i => ?_)
  · rw [Form.holds_or]
    change (x.val i = 0 ∨ x.val i = 1) ↔ x.val i ≤ 1
    omega
  · rw [Form.holds_iff,next,Form.holds_subst,eval_lift]
    rfl

theorem inductionScheme_iff (p : Form (N::Γ)) (e : Env Γ) :
    (inductionScheme p).holds e ↔
      (p.holds (push (t := N) (0 : ℕ) e) →
       (∀ i : ℕ, p.holds (push (t := N) i e) → p.holds (push (t := N) (i+1) e)) →
       ∀ i : ℕ, p.holds (push (t := N) i e)) := by
  exact imp_congr (p.holds_inst Search.zero e)
    (imp_congr (forall_congr' fun i : ℕ => imp_congr Iff.rfl (advance_iff p e i)) Iff.rfl)

end Idempotent_Ultrafilters.Higher.Fc.SmallSearch
