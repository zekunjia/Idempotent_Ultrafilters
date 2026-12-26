module

public import Idempotent_Ultrafilters.FcElementaryProjection

/-!
# Arithmetic comprehension from projection and two coding laws

The degree-two combinators suffice for the term abstraction. Numerical
comparison and decoding pairs enter as explicit hypotheses, with no use
of the rule for arbitrary identities of primitive recursive functions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.SmallSearch

open Ty Term Search

variable {Γ Δ : Ctx} {H : List (Form Γ)}

def testEqual (a b : Term Γ N) :=
  test₂ (fun x y => if x = y then 0 else 1)
    (Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd) (Primrec.const 0) (Primrec.const 1))
    a b

def comparison : Form Γ :=
  let i : Term (N::N::Γ) N := .var (.there .here)
  let j : Term (N::N::Γ) N := .var .here
  .all N (.all N ((isZero (testEqual i j)).iff (.eq i j)))

theorem compare (d : BasicProof H comparison) (a b : Term Γ N) :
    BasicProof H ((isZero (testEqual a b)).iff (.eq a b)) := by
  have e : BasicProof H ((isZero (testEqual (a.wk.subst (plug b)) b)).iff
      (.eq (a.wk.subst (plug b)) b)) := (d.spec a).spec b
  rwa [Term.drop_wk] at e

private theorem descend {ρ : Sub Δ (N::Γ)} (e : NumericSub ρ) :
    NumericSub (fun v => ((lift (t := N) ρ) v).subst bundle) :=
  fun v => (e.liftN v).substitute numeric_bundle

/-- The coding argument only needs representations of atomic equations.
They can be supplied either by a comparison operation or by satisfaction. -/
def Compares (H : List (Form Γ)) : Prop :=
  ∀ {x y : Term (N::Γ) N}, Numeric x → Numeric y → HasCode H (.eq x y)

theorem compares_of_comparison (eq : BasicProof H comparison) : Compares H := by
  intro x y hx hy
  have ht : Numeric (testEqual x y) := .app (.app .prim hx) hy
  exact from_test ht.bracket (compare (eq.wk N) _ _)

theorem numerical_code (eq : Compares H) (pos : BasicProof H positions)
    (proj : BasicProof H projection) {p : Form Δ} (hp : Elementary p)
    {ρ : Sub Δ (N::Γ)} (e : NumericSub ρ) : HasCode H (p.subst ρ) := by
  induction hp with
  | eq x y => exact eq (x.substitute e) (y.substitute e)
  | bot => exact code_bot
  | imp _ _ ih jh => exact code_imp (ih e) (jh e)
  | and _ _ ih jh => exact code_and (ih e) (jh e)
  | ex _ ih =>
    apply code_ex pos proj
    rw [Form.subst_subst]
    exact ih (descend e)
  | all _ ih =>
    apply code_all pos proj
    rw [Form.subst_subst]
    exact ih (descend e)

theorem arithmetic_code (eq : Compares H) (pos : BasicProof H positions)
    (proj : BasicProof H projection) {p : Form (N::Γ)} (hp : Elementary p) :
    HasCode H p := by
  simpa using numerical_code eq pos proj hp (ρ := Term.var) (fun v => .var v)

/-- Express the bound by its two possible values rather than by subtraction. -/
def binary (x : Term Γ R) : Form Γ :=
  .all N ((isZero (atIndex x)).or (.eq (atIndex x) one))

def comprehension (p : Form (N::Γ)) : Form Γ :=
  .ex R (.and (binary (.var .here)) (shows (.var .here) (next p)))

theorem minus_values (x : Term Γ N) :
    BasicProof H ((isZero (minus x)).or (.eq (minus x) one)) := by
  apply Proof.intro
  have e : BasicProof ((isZero (minus x)).neg::H) (isZero x) :=
    .classical (.mp (Proof.add first) (.mp (flip_iff x).right first))
  exact (e.arg (n := 0) (t := N) complementBit).trans (.defining .bitZero)

theorem binary_bar (x : Term Γ R) : BasicProof H (binary (bar x)) := by
  apply Proof.gen
  have e : BasicProof (up H N) (.eq (atIndex (bar x)) (minus (atIndex x))) :=
    bar_eval x.wk (.var .here)
  apply Proof.intro
  exact e.add.trans (.mp (minus_values _) (.intro (.mp (Proof.add first) (e.add.add.trans first))))

theorem double {H : List (Form (N::Γ))} (x : Term Γ R) :
    BasicProof H ((isZero (atIndex (bar (bar x)))).iff (isZero (atIndex x))) := by
  have e (f : Term Γ R) :
      BasicProof H ((isZero (atIndex (bar f))).iff (isZero (atIndex f)).neg) :=
    (zero_congr (bar_eval f.wk (.var .here))).chain (flip_iff _)
  exact (e (bar x)).chain ((e x).negIff.chain
    (.conj (.intro (.classical (.mp (Proof.add first) first)))
      (.intro (.intro (.mp first (Proof.add first))))))

theorem bounded {p : Form (N::Γ)} (d : HasCode H p) :
    BasicProof H (comprehension p) := by
  have w : (comprehension p).wk = comprehension (next p) := by
    simp only [comprehension,shows,Form.wk,Form.iff,Form.subst,next_subst]
    rfl
  apply Proof.obtain d
  rw [w]
  let x : Term (R::Γ) R := .var .here
  let f := bar (bar x)
  apply Proof.witness f
  change BasicProof _ (.and (binary f)
    (shows f ((next (next p)).subst (lift (plug f)))))
  rw [next_drop]
  exact .conj (binary_bar _) (.gen ((double x).chain (Proof.atNew first)))

theorem arithmetic_comprehension (eq : Compares H) (pos : BasicProof H positions)
    (proj : BasicProof H projection) {p : Form (N::Γ)} (hp : Elementary p) :
    BasicProof H (comprehension p) :=
  bounded (arithmetic_code eq pos proj hp)

end Idempotent_Ultrafilters.Higher.Fc.SmallSearch
