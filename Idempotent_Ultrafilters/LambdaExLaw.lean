module

public import Idempotent_Ultrafilters.LambdaApplied
public import Idempotent_Ultrafilters.LambdaSearch
public import Idempotent_Ultrafilters.LambdaLogic

/-! # Syntactic search and the existential test -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

variable {Γ : Ctx} {H : List (Form Γ)}
variable {rules : ArithmeticRules}

open Search

theorem zeroIff {x y : Term Γ N} (h : Proof false H (.eq x y) rules) :
    Proof false H ((Form.eq x .zero).iff (.eq y .zero)) rules :=
  .conj (.intro (h.sym.add.trans first)) (.intro (h.add.trans first))

theorem Compile.exLaw {m : Var Γ F} (hm : searches m ∈ H) (a : Term (N :: Γ) N) :
    Proof false H ((Form.eq (exCode (.var m) a) .zero).iff (.ex N (.eq a .zero))) rules := by
  let t := (Term.var m).app a.lam
  have h : Proof false H (.eq (exCode (.var m) a) (a.inst t)) rules := .defining (.beta a t)
  refine .conj (.intro (.witness t (h.sym.add.trans first))) ?_
  let b : Term (N::Γ) N := a.lam.wk.app (.var .zero)
  have hs : Proof false H (.imp (.ex N (.eq b .zero)) (.eq (exCode (.var m) a) .zero)) rules :=
    .spec a.lam (.hyp hm)
  have hb : Proof false H ((Form.ex N (.eq b .zero)).iff (.ex N (.eq a .zero))) rules :=
    Proof.exIff (zeroIff a.newest)
  exact .intro (.mp hs.add (.mp hb.right.add first))

end Idempotent_Ultrafilters.Higher.Lambda
