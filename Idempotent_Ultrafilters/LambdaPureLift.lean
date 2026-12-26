module

public import Idempotent_Ultrafilters.LambdaValues
public import Idempotent_Ultrafilters.NumericalFrame

/-!
# Universal numerical equations in deciding chains

For an infinite tuple of parameters, coherence is required only for the
finitely many variables in the expression being evaluated. Consequently
the arithmetic equation scheme applies even to tuples for which no single
stage works for all components.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

open Filter

variable {rules : ArithmeticRules} (C : Chain rules)

abbrev frameCarrier : Carrier where
  Num := C.Num
  Real := Elem C R
  Functional := Elem C F
  read := apply C
  answer := apply C
  zero := C.zero
  succ := C.succ
  unary := C.unary
  binary := C.binary

private def filled (x : ℕ → Thread C.tower N) (p : Pure) : Thread C.tower N where
  val n := p.fill (fun i => (x i).val n)
  stable := by
    induction p with
    | var i => exact (x i).stable
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ p ih =>
      filter_upwards [ih] with n e
      exact congrArg Term.succ e
    | prim h p ih =>
      filter_upwards [ih] with n e
      exact congrArg (Term.app (.prim h)) e
    | bin h p q ih jh =>
      filter_upwards [ih,jh] with n e d
      exact congrArg₂ (fun a b => ((Term.bin h).app a).app b) e d

private theorem calc_embed (x : ℕ → Thread C.tower N) (p : Pure) :
    C.frameCarrier.calc (fun i => embed C (x i)) p = embed C (C.filled x p) := by
  induction p with
  | var i | zero => rfl
  | succ p ih =>
    refine (congrArg C.succ ih).trans ?_
    apply (embed_eq C).mpr
    exact Eventually.of_forall fun n => Proof.defining
      (.beta (.succ (.var .zero)) ((C.filled x p).val n))
  | prim h p ih => exact congrArg (C.unary h) ih
  | bin h p q ih jh => exact congrArg₂ (C.binary h) ih jh

/-- Transfer of every pure universal equation of the numerical language. -/
theorem arith (C : Chain) (p q : Pure) (h : ∀ x, p.val x = q.val x) (x : ℕ → C.Num) :
    C.frameCarrier.calc x p = C.frameCarrier.calc x q := by
  choose y hy using fun i => embed_surjective C N (x i)
  rw [← funext hy,calc_embed,calc_embed]
  apply (embed_eq C).mpr
  exact Eventually.of_forall fun n =>
    Proof.defining (.arithmetic p q (PrimEquation.complete h) (fun i => (y i).val n))

theorem succ_ne_zero (x : C.Num) : C.succ x ≠ C.zero := by
  obtain ⟨t,rfl⟩ := embed_surjective C N x
  let u := fun _ : ℕ => t
  have a := C.calc_embed u (.succ (.var 0))
  intro e
  have b : embed C (C.filled u (.succ (.var 0))) = C.zero := a.symm.trans e
  unfold zero at b
  obtain ⟨n,b⟩ := ((embed_eq C).mp b).exists
  exact (C.stage n).safe (.mp (.nonzero (t.val n)) b)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
