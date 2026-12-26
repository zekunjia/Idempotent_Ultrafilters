module

public import Idempotent_Ultrafilters.PrimaryExtraSubst

/-!
# Direct-query syntax

The direct atom asks about the input itself. Its answer is independent of
all numerical variables. A positive formula permits negation in oracle-free
subformulas, but otherwise uses only monotone connectives and quantifiers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Primary.Formula

def direct : Formula := .ask (.input (.arg 0))

inductive Signed : Formula → Prop where
  | plain {f} : f.NoOracle → Signed f
  | atom : Signed direct
  | neg {f} : Signed f → Signed f.neg
  | conj {f g} : Signed f → Signed g → Signed (f.conj g)
  | ex {f} : Signed f → Signed f.ex

inductive Positive : Formula → Prop where
  | plain {f} : f.NoOracle → Positive f
  | atom : Positive direct
  | conj {f g} : Positive f → Positive g → Positive (f.conj g)
  | disj {f g} : Positive f → Positive g → Positive (f.disj g)
  | ex {f} : Positive f → Positive f.ex
  | all {f} : Positive f → Positive f.all

variable {f g : Formula}

theorem Signed.disj (h : Signed f) (a : Signed g) : Signed (f.disj g) :=
  .neg (.conj (.neg h) (.neg a))

theorem Positive.signed (h : Positive f) : Signed f := by
  induction h with
  | plain h => exact .plain h
  | atom => exact .atom
  | conj _ _ ih jh => exact .conj ih jh
  | disj _ _ ih jh => exact .disj ih jh
  | ex _ ih => exact .ex ih
  | all _ ih => exact .neg (.ex (.neg ih))

def answer (b : Bool) : Formula → Formula
  | .ask _ => .equal .zero (if b then .zero else .succ .zero)
  | .equal t u => .equal t u
  | .neg f => .neg (f.answer b)
  | .conj f g => .conj (f.answer b) (g.answer b)
  | .ex f => .ex (f.answer b)

theorem answer_plain (b : Bool) (f : Formula) : (f.answer b).NoOracle := by
  induction f with
  | ask | equal => trivial
  | neg _ ih | ex _ ih => exact ih
  | conj _ _ ih jh => exact ⟨ih,jh⟩

theorem NoOracle.answer_eq (h : f.NoOracle) (b : Bool) : f.answer b = f := by
  induction f with
  | equal => rfl
  | ask => exact False.elim h
  | neg _ ih | ex _ ih => rw [answer,ih h]
  | conj _ _ ih jh => rw [answer,ih h.1,jh h.2]

variable (U : Ultrafilter ℕ) (X : Set ℕ) (B : ℕ → ℕ) (v : List ℕ)

theorem eval_direct : direct.eval U (bits X) B v ↔ X ∈ U := by
  have e : support ((Term.input (.arg 0)).query (bits X) B v) = X := by
    ext i
    change decide (Term.digit (bits X i) = 0) = true ↔ i ∈ X
    rw [decide_eq_true_eq, ← bits_true X i]
    cases bits X i <;> simp [Term.digit]
  rw [direct,eval,e]

theorem eval_disj (f g : Formula) (x : ℕ → Bool) :
    (f.disj g).eval U x B v ↔ f.eval U x B v ∨ g.eval U x B v := by
  simp only [disj,eval]
  tauto

theorem eval_all (f : Formula) (x : ℕ → Bool) :
    f.all.eval U x B v ↔ ∀ n, f.eval U x B (n::v) := by
  simp [all,eval]

theorem Signed.specialize (h : Signed f) {b : Bool} (hb : X ∈ U ↔ b = true) :
    f.eval U (bits X) B v ↔ (f.answer b).eval U (bits X) B v := by
  induction h generalizing v with
  | plain hf => rw [hf.answer_eq]
  | atom =>
    rw [eval_direct,hb]
    cases b <;> simp [direct,answer,eval,Term.eval]
  | neg _ ih => exact not_congr (ih v)
  | conj _ _ ih jh => exact and_congr (ih v) (jh v)
  | ex _ ih => exact exists_congr fun i => ih (i::v)

theorem Positive.monotone (h : Positive f) (x : ℕ → Bool) :
    (f.answer false).eval U x B v → (f.answer true).eval U x B v := by
  induction h generalizing v with
  | plain hf => rw [hf.answer_eq,hf.answer_eq]; exact id
  | atom => simp [direct,answer,eval,Term.eval]
  | conj _ _ ih jh => exact fun a => ⟨ih _ a.1,jh _ a.2⟩
  | @disj f g _ _ ih jh =>
    change ((f.answer false).disj (g.answer false)).eval U x B v →
      ((f.answer true).disj (g.answer true)).eval U x B v
    rw [eval_disj,eval_disj]
    exact Or.imp (ih v) (jh v)
  | ex _ ih => exact fun ⟨n,a⟩ => ⟨n,ih _ a⟩
  | @all f _ ih =>
    change (f.answer false).all.eval U x B v → (f.answer true).all.eval U x B v
    rw [eval_all,eval_all]
    exact fun a n => ih _ (a n)

/-- Read a separate column of a common parameter in place of the original
parameter. The address term is either zero or one. -/
def column (b : Bool) : Formula → Formula
  | .ask t => .ask t
  | .equal t u =>
    let c : Term → Term := fun s => .param (.pair (if b then .succ .zero else .zero) s)
    .equal (t.substitute c Term.arg) (u.substitute c Term.arg)
  | .neg f => .neg (f.column b)
  | .conj f g => .conj (f.column b) (g.column b)
  | .ex f => .ex (f.column b)

theorem NoOracle.column_plain (h : f.NoOracle) (b : Bool) : (f.column b).NoOracle := by
  induction f with
  | ask => exact False.elim h
  | equal => trivial
  | neg _ ih | ex _ ih => exact ih h
  | conj _ _ ih jh => exact ⟨ih h.1,jh h.2⟩

theorem NoOracle.eval_column (h : f.NoOracle) (x : ℕ → Bool) (b : Bool) :
    (f.column b).eval U x B v ↔ f.eval U x (fun i => B (Nat.pair b.toNat i)) v := by
  induction f generalizing v with
  | ask => exact False.elim h
  | equal t u =>
    let c : Term → Term := fun s => .param (.pair (if b then .succ .zero else .zero) s)
    have e (a : Term) : (a.substitute c Term.arg).eval x B v =
        a.eval x (fun i => B (Nat.pair b.toNat i)) v :=
      a.eval_substitute (fun _ _ => by cases b <;> rfl) (fun _ => rfl)
    exact iff_of_eq (congrArg₂ Eq (e t) (e u))
  | neg _ ih => exact not_congr (ih _ h)
  | conj _ _ ih jh => exact and_congr (ih _ h.1) (jh _ h.2)
  | ex _ ih => exact exists_congr fun _ => ih _ h

end Idempotent_Ultrafilters.Primary.Formula
