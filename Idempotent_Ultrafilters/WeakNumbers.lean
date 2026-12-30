module

public import Idempotent_Ultrafilters.WeakTransform

/-! # Uniform queries at all internal heights without indexed identities -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

open Internal Scope

variable {C : Frame false} (d : Weak C)


noncomputable def numbers (p q : Truth.Expr) : PRCode 1 :=
  .prec ((d.transform q).at1 (numeral start)) ((d.transform p).at1 (.get 1))

theorem start_eval (p q : Truth.Expr) :
    d.M.unary (d.numbers p q) C.zero = d.M.unary (d.transform q) (C.numeral start) := by
  rw [PRCode.Model.unary,numbers,d.implements.zero,PRCode.v1,d.M.run_prec_zero,
    d.M.run_at1,numeral_run]

theorem next_eval (p q : Truth.Expr) (x : C.Num) :
    d.M.unary (d.numbers p q) (C.succ x) =
      d.M.unary (d.transform p) (d.M.unary (d.numbers p q) x) := by
  rw [PRCode.Model.unary,numbers,d.implements.succ,PRCode.v1,d.M.run_prec_succ,
    d.M.run_at1,d.M.run_get]
  rfl

theorem poly_run {Γ : Ctx} {f : Args C Γ → C.Num} (p : PRCode 1) (a : Poly C Γ f) :
    Poly C Γ fun e => d.M.unary p (f e) := by
  obtain ⟨v,w⟩ := d.captured (PRCode.Model.Computed.run p Fin.elim0)
  exact (Poly.read v a).congr fun _ => w _

variable [C.SyntaxLaws] {A : C.Num → Prop} {T : C.Real}

theorem numbers_correct (h : C.Clauses A T) (p q : Truth.Expr) {Y : C.Num → C.Num → Prop}
    (y : Binary C Y) (a : ∀ z, Y C.zero z ↔ C.run A A q z)
    (b : ∀ i z, Y (C.succ i) z ↔ C.run A (Y i) p z) (i : C.Num) :
    names T (d.M.unary (d.numbers p q) i) (Y i) := by
  let _ := d.numerals
  let P (j : C.Num) := names T (d.M.unary (d.numbers p q) j) (Y j)
  have test : Numeric C [N] (fun e => P e.2) := by
    unfold P names
    apply Numeric.all d.projects
    exact (sat_test T (d.poly_run (d.numbers p q) Poly.last.wk) Poly.last).iff
      (y.on Poly.last.wk (Poly.last.rd (.const C.zero)))
  apply Numeric.induct (P := P) test _ _ i
  · unfold P
    rw [start_eval]
    exact fun s => (d.transform_eval h q (evalStart h) s).trans (a _).symm
  · intro j ih
    unfold P
    rw [next_eval]
    exact fun s => (d.transform_eval h p ih s).trans (b j _).symm

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
