module

public import Idempotent_Ultrafilters.LambdaCommonNumbers

/-! # Internal equivalence of recursion-only filter formulas -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Vocabulary

open Lambda Lambda.Henkin Lambda.CoreSearch

variable {Γ : Ctx} {C : Chain .recursion} {e : Assignment C.tower Γ}
variable {V : Vocabulary} (k : V.Core)
include k

theorem expanded_later (x : Term Γ R) (i : Term Γ N) :
    C.Holds e ((Form.ex N (.and (greater (.var .zero) i.wk)
      (.eq (.app x.wk (.var .zero)) .zero))).expand V.expansion) ↔
      C.Holds e (later (x.expand V.expansion) (i.expand V.expansion)) := by
  simp only [later,Search.isZero,Form.expand,Chain.holds_ex,Chain.holds_and,
    expanded_greater k,Chain.holds_eq,Term.expand_wk,Term.expand,Chain.val_app,
    Chain.val_var,Chain.val_add,Chain.val_succ,Chain.val_wk,Chain.val_zero]
  constructor
  · rintro ⟨a,⟨m,hm⟩,d⟩
    obtain ⟨b,rfl⟩ := embed_surjective C N m
    exact ⟨b,(congrArg (apply C (C.val e (x.expand V.expansion))) hm).trans d⟩
  · rintro ⟨a,d⟩
    obtain ⟨b,hb⟩ := embed_surjective C N
      (C.plus (C.succ (C.val e (i.expand V.expansion))) (embed C a))
    refine ⟨b,⟨embed C a,hb.symm⟩,?_⟩
    change apply C _ (embed C b) = C.zero
    rw [hb]
    exact d

theorem expanded_free (u : Var Γ F) :
    C.Holds e ((free (.var u)).expand V.expansion) ↔ C.Holds e (freeness u) := by
  let U := embed C (e u)
  let w : Term (R::Γ) R := .var .zero
  let a : Term (R::R::Γ) R := .var (.succ .zero)
  let b : Term (R::R::Γ) R := .var .zero
  let pairEnv (x y : Thread C.tower R) : Assignment C.tower (R::R::Γ) :=
    Assignment.cons y (Assignment.cons x e)
  let digit (x : Thread C.tower R) := C.val (Assignment.cons x e) (opposite (opposite w))
  have eq (hn : ∀ x : Thread C.tower R, apply C U (embed C x) = apply C U (digit x))
      (x y : Thread C.tower R) :
      apply C U (C.val (pairEnv x y) ((cap a b).expand V.expansion)) =
        apply C U (C.val (pairEnv x y) (meet a b)) := by
    refine (hn (Assignment.eval (pairEnv x y) ((cap a b).expand V.expansion))).trans
      (Eq.trans ?_ (hn (Assignment.eval (pairEnv x y) (meet a b))).symm)
    apply congrArg (apply C U)
    apply Chain.funext
    intro i
    unfold digit
    rw [Chain.normalized,Chain.normalized]
    exact congrArg C.indicator (propext (expanded_cap (e := pairEnv x y) k a b i))
  have tail (x : Thread C.tower R) (n : Thread C.tower N) :=
    expanded_later (e := Assignment.cons n (Assignment.cons x e)) k w.wk (.var .zero)
  have neg (x : Thread C.tower R) :
      C.Holds (Assignment.cons x e) (((mem (.var (.succ u)) w).or
        (mem (.var (.succ u)) (Lambda.bar w))).expand V.expansion) ↔
      C.Holds (Assignment.cons x e) (mem (.var (.succ u)) w) ∨
        C.Holds (Assignment.cons x e) (mem (.var (.succ u)) (opposite w)) := by
    change C.Holds (Assignment.cons x e) ((mem (.var (.succ u)) w).or
      (mem (.var (.succ u)) ((Lambda.bar w).expand V.expansion))) ↔ _
    rw [Chain.holds_or,mem,mem,mem]
    simp only [Chain.holds_eq,Chain.val_app,expanded_bar k]
    rfl
  have sg (x : Thread C.tower R) :=
    expanded_sign (e := Assignment.cons x e) k w
  simp only [free,freeness,requirements,Form.expand,Chain.holds_and,Chain.holds_imp,
    Chain.holds_all,Chain.holds_or,Chain.holds_eq]
  constructor
  · rintro ⟨d,h,j,t,s⟩
    have norm (x : Thread C.tower R) : apply C U (embed C x) = apply C U (digit x) :=
      (s x).trans (congrArg (apply C U) (sg x))
    refine ⟨⟨fun x => ?_,fun x hx n => (tail x n).mp (t x hx n)⟩,
      fun x y hx => h x y (Chain.holds_eq.mpr ((eq norm x y).trans (Chain.holds_eq.mp hx))),
      fun x y hx hy => Chain.holds_eq.mpr ((eq norm x y).symm.trans
        (Chain.holds_eq.mp (j x y hx hy))),norm⟩
    exact (neg x).mp (d x)
  · rintro ⟨⟨d,t⟩,h,j,norm⟩
    refine ⟨fun x => ?_,
      fun x y hx => h x y (Chain.holds_eq.mpr ((eq norm x y).symm.trans (Chain.holds_eq.mp hx))),
      fun x y hx hy => Chain.holds_eq.mpr ((eq norm x y).trans
        (Chain.holds_eq.mp (j x y hx hy))),
      fun x hx n => (tail x n).mpr (t x hx n),fun x =>
        (norm x).trans (congrArg (apply C U) (sg x)).symm⟩
    exact (neg x).mpr (d x)

end Idempotent_Ultrafilters.Higher.PRCode.Vocabulary
