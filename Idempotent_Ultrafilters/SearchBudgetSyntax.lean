module

public import Idempotent_Ultrafilters.LambdaStrictLogic
public import Idempotent_Ultrafilters.LambdaSKLogic

/-!
# A common numerical fragment of the three-sort and combinatory calculi

The program constructors here abbreviate fixed expressions, not arbitrary
functions supplied by an interpretation. The two expansions are given
separately, so the deductive trace need not invoke a normalization theorem
for unrestricted lambda terms.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Budget

variable {Γ Δ : Ctx} {t σ : Ty}

theorem num : Small N := .inl rfl
theorem real : Small R := .inr (.inl rfl)
theorem fn : Small F := .inr (.inr rfl)

inductive Expr (Γ : Ctx) : Ty → Type
  | var {t : Ty} (v : Var Γ t) : Expr Γ t
  | zero : Expr Γ N
  | succ (x : Expr Γ N) : Expr Γ N
  | app (f : Expr Γ R) (i : Expr Γ N) : Expr Γ N
  | ask (u : Expr Γ F) (f : Expr Γ R) : Expr Γ N
  | add (x y : Expr Γ N) : Expr Γ N
  | lower (x : Expr Γ N) : Expr Γ N
  | sub (x y : Expr Γ N) : Expr Γ N
  | gate (x y : Expr Γ N) : Expr Γ N
  | scan (f : Expr Γ R) : Expr Γ R
  | bar (f : Expr Γ R) : Expr Γ R

abbrev Sub (Γ Δ : Ctx) := ∀ {t : Ty}, Var Γ t → Expr Δ t

namespace Expr

def one : Expr Γ N := .succ .zero

def subst : {t : Ty} → Expr Γ t → Sub Γ Δ → Expr Δ t
  | _, .var v, s => s v
  | _, .zero, _ => .zero
  | _, .succ x, s => .succ (x.subst s)
  | _, .app f i, s => .app (f.subst s) (i.subst s)
  | _, .ask u f, s => .ask (u.subst s) (f.subst s)
  | _, .add x y, s => .add (x.subst s) (y.subst s)
  | _, .lower x, s => .lower (x.subst s)
  | _, .sub x y, s => .sub (x.subst s) (y.subst s)
  | _, .gate x y, s => .gate (x.subst s) (y.subst s)
  | _, .scan f, s => .scan (f.subst s)
  | _, .bar f, s => .bar (f.subst s)

def wk (x : Expr Γ t) : Expr (σ::Γ) t := x.subst fun v => .var (.succ v)

def plug (x : Expr Γ t) : Sub (t::Γ) Γ
  | _, .zero => x
  | _, .succ v => .var v

def lift (s : Sub Γ Δ) : Sub (t::Γ) (t::Δ)
  | _, .zero => .var .zero
  | _, .succ v => (s v).wk

def advance : Sub (N::Γ) (N::Γ)
  | _, .zero => .succ (.var .zero)
  | _, .succ v => .var (.succ v)

def inst (b : Expr (σ::Γ) t) (x : Expr Γ σ) := b.subst (plug x)

theorem drop (x : Expr Γ t) (y : Expr Γ σ) : x.wk.inst y = x := by
  induction x <;> simp_all only [inst,wk,subst,plug]

end Expr

inductive Sentence : Ctx → Type
  | eq {Γ : Ctx} (x y : Expr Γ N) : Sentence Γ
  | bot {Γ : Ctx} : Sentence Γ
  | imp {Γ : Ctx} (p q : Sentence Γ) : Sentence Γ
  | and {Γ : Ctx} (p q : Sentence Γ) : Sentence Γ
  | all {Γ : Ctx} {t : Ty} (s : Small t) (p : Sentence (t::Γ)) : Sentence Γ
  | ex {Γ : Ctx} {t : Ty} (s : Small t) (p : Sentence (t::Γ)) : Sentence Γ

namespace Sentence

def neg (p : Sentence Γ) : Sentence Γ := .imp p .bot

def subst : {Γ Δ : Ctx} → Sentence Γ → Sub Γ Δ → Sentence Δ
  | _, _, .eq x y, s => .eq (x.subst s) (y.subst s)
  | _, _, .bot, _ => .bot
  | _, _, .imp p q, s => .imp (p.subst s) (q.subst s)
  | _, _, .and p q, s => .and (p.subst s) (q.subst s)
  | _, _, .all a p, s => .all a (p.subst (Expr.lift s))
  | _, _, .ex a p, s => .ex a (p.subst (Expr.lift s))

def wk (p : Sentence Γ) : Sentence (t::Γ) := p.subst fun v => .var (.succ v)

def inst (p : Sentence (t::Γ)) (x : Expr Γ t) : Sentence Γ := p.subst (Expr.plug x)

inductive QFree : Sentence Γ → Prop
  | eq {x y : Expr Γ N} : QFree (.eq x y)
  | bot : QFree .bot
  | imp {p q : Sentence Γ} : QFree p → QFree q → QFree (.imp p q)

end Sentence

def extend (H : List (Sentence Γ)) (t : Ty) := H.map fun p => p.wk (t := t)

open Expr

def isZero (x : Expr Γ N) := Sentence.eq x zero
def mem (u : Expr Γ F) (f : Expr Γ R) := isZero (u.ask f)
def hasZero (v : Var Γ R) := Sentence.ex num (isZero (app (.var (.succ v)) (.var .zero)))
def detected (u : Var Γ F) (v : Var Γ R) := mem (.var u) (scan (.var v))

def above (f : Expr Γ R) (i : Expr Γ N) :=
  Sentence.ex num (.and (isZero (sub (.var .zero) i.wk)).neg
    (isZero (f.wk.app (.var .zero))))

def inputs (u : Var Γ F) : Sentence Γ :=
  let f : Expr (R::Γ) R := .var .zero
  let U : Expr (R::Γ) F := .var (.succ u)
  .and (.all real (.imp (mem U f).neg (mem U (bar f))))
    (.all real (.imp (mem U f) (.all num (above f.wk (.var .zero)))))

def matrix (u : Var Γ F) : Sentence (N::R::Γ) :=
  .imp (detected (.succ (.succ u)) (.succ .zero))
    (isZero (app (.var (.succ .zero)) (.var .zero)))

def selected (u m : Var Γ F) : Sentence Γ :=
  .all real (.imp (detected (.succ u) .zero)
    (isZero (app (.var .zero) (ask (.var (.succ m)) (.var .zero)))))

def searches (m : Var Γ F) : Sentence Γ :=
  .all real (.imp (hasZero .zero)
    (isZero (app (.var .zero) (ask (.var (.succ m)) (.var .zero)))))

def select (u : Var Γ F) : Sentence Γ :=
  .imp (.all real (.ex num (matrix u))) (.ex fn (selected (.succ u) .zero))

end Idempotent_Ultrafilters.Higher.Lambda.Budget
