module

public import Idempotent_Ultrafilters.FcValues

/-! # Pointwise numerical operations in a combinator chain

The constant and distribution equations work first at arbitrary low
arity. Their one- and two-argument instances give composition and
pointwise lifting without an abstraction primitive.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain

open Ty Filter

variable {rules : ArithmeticRules}

variable (C : Chain rules) {r k : ℕ}

def constant (x : Elem C (low r)) : Elem C (low (r+1)) :=
  apply C r (arr 0 (low r)) (C.val C.emptyAssignment (.K r 0)) x

def dist (f : Elem C (low (k+2))) (g : Elem C R) : Elem C (low (k+1)) :=
  apply C 1 (low (k+1)) (apply C (k+2) (arr 1 (low (k+1)))
    (C.val C.emptyAssignment (.S k)) f) g

theorem constant_app (x : Elem C (low r)) (i : C.Num) :
    apply C 0 (low r) (C.constant x) i = x := by
  obtain ⟨a,rfl⟩ := embed_surjective C _ x
  obtain ⟨b,rfl⟩ := embed_surjective C _ i
  apply (embed_eq C).mpr
  exact Eventually.of_forall fun n => Proof.defining (.const (a.val n) (b.val n))

theorem dist_app (f : Elem C (low (k+2))) (g : Elem C R) (i : C.Num) :
    apply C 0 (low k) (C.dist f g) i =
      apply C 0 (low k) (apply C 0 (low (k+1)) f i) (apply C 0 N g i) := by
  obtain ⟨a,rfl⟩ := embed_surjective C _ f
  obtain ⟨b,rfl⟩ := embed_surjective C _ g
  obtain ⟨c,rfl⟩ := embed_surjective C _ i
  apply (embed_eq C).mpr
  exact Eventually.of_forall fun n => Proof.defining (.distribute (a.val n) (b.val n) (c.val n))

def compose (a b : Elem C R) : Elem C R := C.dist (C.constant a) b

theorem compose_app (a b : Elem C R) (i : C.Num) :
    apply C 0 N (C.compose a b) i = apply C 0 N a (apply C 0 N b i) := by
  unfold compose
  rw [dist_app,constant_app]

def zip (f : Elem C (low 2)) (a b : Elem C R) : Elem C R :=
  C.dist (C.dist (C.constant f) a) b

theorem zip_app (f : Elem C (low 2)) (a b : Elem C R) (i : C.Num) :
    apply C 0 N (C.zip f a b) i =
      apply C 0 N (apply C 0 R f (apply C 0 N a i)) (apply C 0 N b i) := by
  unfold zip
  rw [dist_app,dist_app,constant_app]

theorem constantReal (x : C.Num) : ∃ f : Elem C R, ∀ i, apply C 0 N f i = x :=
  ⟨C.constant x,C.constant_app x⟩

theorem composeReal (a b : Elem C R) :
    ∃ f : Elem C R, ∀ i, apply C 0 N f i = apply C 0 N a (apply C 0 N b i) :=
  ⟨C.compose a b,C.compose_app a b⟩

theorem unaryReal {g : ℕ → ℕ} (hg : Primrec g) (a : Elem C R) :
    ∃ f : Elem C R, ∀ i, apply C 0 N f i = C.unary hg (apply C 0 N a i) :=
  C.composeReal (C.prim hg) a

theorem binaryReal {g : ℕ → ℕ → ℕ} (hg : Primrec₂ g) (a b : Elem C R) :
    ∃ f : Elem C R, ∀ i, apply C 0 N f i =
      C.binary hg (apply C 0 N a i) (apply C 0 N b i) :=
  ⟨C.zip (C.bin hg) a b,C.zip_app _ _ _⟩

variable {C} {Γ : Ctx} {e : Assignment C.tower Γ}

theorem val_bar (x : Term Γ R) (i : C.Num) :
    apply C 0 N (C.val e (bar x)) i =
      C.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) (apply C 0 N (C.val e x) i) := by
  have h := C.compose_app (C.prim (f := fun a => 1 - a)
    (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)) (C.val e x) i
  apply Eq.trans _ h
  rfl

theorem val_sign (x : Term Γ R) (i : C.Num) :
    apply C 0 N (C.val e (sign x)) i =
      C.unary (Primrec.nat_min.comp Primrec.id (Primrec.const 1)) (apply C 0 N (C.val e x) i) :=
  C.compose_app (C.prim (f := fun a => min a 1)
    (Primrec.nat_min.comp Primrec.id (Primrec.const 1))) (C.val e x) i

theorem val_cap (x y : Term Γ R) (i : C.Num) :
    apply C 0 N (C.val e (cap x y)) i =
      C.binary Primrec.nat_max (apply C 0 N (C.val e x) i) (apply C 0 N (C.val e y) i) :=
  C.zip_app (C.bin Primrec.nat_max) (C.val e x) (C.val e y) i

/-- Quantifier-free induction suffices to propagate the zero set of
any single real through the entire numerical sort. -/
theorem real_induction (C : Chain rules) (f : Elem C R)
    (hz : apply C 0 N f C.zero = C.zero)
    (hs : ∀ x, apply C 0 N f x = C.zero → apply C 0 N f (C.succ x) = C.zero) :
    ∀ x, apply C 0 N f x = C.zero := by
  obtain ⟨a,rfl⟩ := embed_surjective C R f
  let p : Form [N,R] := .eq (.app 0 N (.var (.there .here)) (.var .here)) (.num 0)
  let q : Form [R] := .all N (.imp p (p.subst advance))
  have d : Proof false [] (.imp (p.inst (.num 0)) (.imp q (.all N p))) rules := by
    apply Proof.intro
    apply Proof.intro
    apply Proof.induction p (.inr (.matrix (.eq _ _))) first.add
    have fwd : Proof false (p :: up [q, p.inst (.num 0)] N) q.wk rules := first.add
    exact .mp (.spec (.var .here) fwd) first
  let v : Assignment C.tower [R] := Assignment.cons a C.emptyAssignment
  have start : C.Holds v (p.inst (.num 0)) := holds_eq.mpr hz
  have step : C.Holds v q := by
    apply holds_all.mpr
    intro b
    apply holds_imp.mpr
    intro h
    exact holds_eq.mpr (hs (embed C b) (holds_eq.mp h))
  have all := holds_all.mp (holds_imp.mp (holds_imp.mp (proof d (by simp)) start) step)
  intro x
  obtain ⟨b,rfl⟩ := embed_surjective C N x
  exact holds_eq.mp (all b)

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain
