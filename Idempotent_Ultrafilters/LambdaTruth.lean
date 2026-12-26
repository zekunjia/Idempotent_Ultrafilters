module

public import Idempotent_Ultrafilters.LambdaForm
public import Idempotent_Ultrafilters.LambdaRename
public import Idempotent_Ultrafilters.ArithFunctional
public import Idempotent_Ultrafilters.ArithDiagonal
public import Idempotent_Ultrafilters.FcTruth

/-!
# Failure of uniform ranked truth in the arithmetic type structure

The sentence uses ordinary variables of type one for its two real
parameters and numerical quantification for each evaluation step.
The semantics identifies these parameters with exactly the arithmetic
reals. A table satisfying the sentence would code prefix satisfaction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Internal Internal.Jump Internal.Jump.Prefix
open Internal.Truth (Rel)
open Arith

variable {Γ : Ctx}

def pair (n m : Term Γ N) : Term Γ N := .app (.app (.bin Primrec₂.natPair) n) m

def lookup (t : Term Γ R) (r z : Term Γ N) : Form Γ :=
  .eq (.app t (pair r z)) .zero

def row : Jump.Formula → {Γ : Ctx} → Term Γ R → Term Γ N → Term Γ N → Form Γ
  | .zero, _, _, _, z => .eq z .zero
  | .read, _, t, r, z => lookup t r z
  | .neg p, _, t, r, z => (row p t r z).neg
  | .both p q, _, t, r, z => .and (row p t r z) (row q t r z)
  | .ex p, _, t, r, z => .ex N (row p t.wk r.wk (pair z.wk (.var .zero)))
  | .pre _ hf p, _, t, r, z => row p t r (.app (.prim hf) z)

def decode (c : R.den) (r : ℕ) : Rel := fun z => c (Nat.pair r z) = 0

theorem row_numerical (p : Jump.Formula) (t : Term Γ R) (r z : Term Γ N) :
    Lambda.Numerical (row p t r z) := by
  induction p generalizing Γ with
  | zero | read => exact .eq _ _
  | neg p ih => exact .imp (ih _ _ _) .bot
  | both p q ih jh => exact .and (ih _ _ _) (jh _ _ _)
  | pre f hf p ih => exact ih t r (.app (.prim hf) z)
  | ex p ih => exact .ex (ih t.wk r.wk (pair z.wk (.var .zero)))

theorem row_eval (p : Jump.Formula) (t : Term Γ R) (r z : Term Γ N) (e : ctx Γ) :
    (row p t r z).holds e ↔ p.eval (decode (t.interp e) (r.interp e)) (z.interp e) := by
  induction p generalizing Γ with
  | zero | read => rfl
  | neg p ih => exact not_congr (ih _ _ _ _)
  | both p q ih jh => exact and_congr (ih _ _ _ _) (jh _ _ _ _)
  | pre f hf p ih => exact ih t r (.app (.prim hf) z) e
  | ex p ih =>
    refine exists_congr fun i : N.den => ?_
    refine (ih (Γ := N :: Γ) t.wk r.wk (pair z.wk (.var .zero)) (e,i)).trans ?_
    exact Iff.of_eq (congr
      (congrArg p.eval (congr (congrArg decode (t.interp_wk e i)) (r.interp_wk e i)))
      (congrArg (fun k => Nat.pair k i) (z.interp_wk e i)))

def ranked (b t : Term Γ R) : Form Γ :=
  let z : Term (N::Γ) N := .var .zero
  let r : Term (N::N::Γ) N := .var (.succ .zero)
  let w : Term (N::N::Γ) N := .var .zero
  .and (.all N ((lookup t.wk .zero z).iff (.eq (.app b.wk (.app (.prim arg_pr) z)) .zero)))
    (.all N (.all N ((lookup t.wk.wk r.succ w).iff (row step t.wk.wk r w))))

theorem ranked_numerical (b t : Term Γ R) : Lambda.Numerical (ranked b t) := by
  have iff_num {Δ : Ctx} {p q : Form Δ} (hp : Lambda.Numerical p)
      (hq : Lambda.Numerical q) : Lambda.Numerical (p.iff q) :=
    .and (.imp hp hq) (.imp hq hp)
  exact .and (.all (iff_num (.eq _ _) (.eq _ _)))
    (.all (.all (iff_num (.eq _ _) (row_numerical step _ _ _))))

theorem ranked_eval (b t : Term Γ R) (e : ctx Γ) :
    (ranked b t).holds e ↔ Fc.Ranked (fun n => b.interp e n = 0) (decode (t.interp e)) := by
  refine and_congr (forall_congr' fun z : N.den => ?_)
    (forall_congr' fun r : N.den => forall_congr' fun z : N.den => ?_)
  · refine (Form.holds_iff (Γ := N::Γ) _ _ (e,z)).trans ?_
    exact iff_congr
      (Iff.of_eq (congrArg (fun v => decode v 0 z) (t.interp_wk e z)))
      (Iff.of_eq (congrArg (fun v : R.den => v (arg z) = 0) (b.interp_wk e z)))
  · refine (Form.holds_iff (Γ := N::N::Γ) _ _ ((e,r),z)).trans ?_
    have ht := ((t.wk (τ := N)).interp_wk (τ := N) (e,r) z).trans (t.interp_wk e r)
    exact iff_congr (Iff.of_eq (congrArg (fun v => decode v (Nat.succ r) z) ht))
      ((row_eval (Γ := N::N::Γ) step t.wk.wk (.var (.succ .zero)) (.var .zero) ((e,r),z)).trans
        (Iff.of_eq (congrArg (fun v => step.eval (decode v r) z) ht)))

def truth : Form [] :=
  .all R (.ex R (ranked (.var (.succ .zero)) (.var .zero)))

theorem truth_iff : truth.holds () ↔ Truth.TruthSets arithmetic := by
  rw [← Fc.ranked_iff numerical.primitive]
  constructor
  · intro h B hb
    obtain ⟨b,hb⟩ := hb
    obtain ⟨t,ht⟩ := h (realEquiv.symm b)
    refine ⟨decode t,⟨realEquiv t,fun _ => Iff.rfl⟩,?_⟩
    have he : B = (fun n => b.val n = 0) := by
      funext n
      exact propext (hb n).symm
    rw [he]
    exact (ranked_eval (Γ := [R,R]) (.var (.succ .zero)) (.var .zero)
      (((),realEquiv.symm b),t)).mp ht
  · intro h b
    obtain ⟨Y,⟨t,ht⟩,hy⟩ := h (fun n => b n = 0) ⟨realEquiv b,fun _ => Iff.rfl⟩
    refine ⟨realEquiv.symm t,(ranked_eval _ _ _).mpr ?_⟩
    have he : Y = decode (realEquiv.symm t) := by
      funext r z
      exact propext (ht (r,z)).symm
    rw [he] at hy
    exact hy

theorem truth_false : ¬ truth.holds () :=
  fun h => Arith.not_truth (truth_iff.mp h)

end Idempotent_Ultrafilters.Higher.Lambda
