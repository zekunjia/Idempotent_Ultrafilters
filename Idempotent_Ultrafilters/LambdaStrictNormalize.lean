module

public import Idempotent_Ultrafilters.LambdaStrictForm
public import Idempotent_Ultrafilters.LambdaStrictPointwise
public import Idempotent_Ultrafilters.LambdaStrictLogicSound

/-! # Normalization of complete derivations into three-sort syntax -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

theorem translate_equal (s : Small σ) (x y : Term Γ σ) :
    EqForm (translate (Equal σ x y)) (Equal σ (reduce x) (reduce y)) := by
  rcases s with rfl|rfl|rfl
  · exact translate_legal (.eq x y)
  · have a : Small N := .inl rfl
    rw [Equal,translate,ite_eq_left a,Equal]
    exact .all a (.eq (reduce_app_newest (.inl rfl) x) (reduce_app_newest (.inl rfl) y))
  · have a : Small R := .inr (.inl rfl)
    rw [Equal,translate,ite_eq_left a,Equal]
    exact .all a (.eq (reduce_app_newest (.inr rfl) x) (reduce_app_newest (.inr rfl) y))

theorem translate_choice (p : Form (N::R::Γ)) :
    EqForm (translate (choice R p)) (choice R (translate p)) := by
  have r : Small R := .inr (.inl rfl)
  have f : Small F := .inr (.inr rfl)
  have n : Small N := .inl rfl
  simp only [choice,translate,r,f,n,ite_true]
  exact .imp (.all r (.ex n (translate_legal p))) (.ex f (.all r (Parallel.choose.form p)))

def normalizer : Translation where
  form := translate
  term := reduce
  fit := reduce_fit
  legal := translate_legal
  qf := translate_qf
  bot := rfl
  imp _ _ := rfl
  and _ _ := rfl
  all h _ := by rw [translate,ite_eq_left h]
  ex h _ := by rw [translate,ite_eq_left h]
  eq _ _ := rfl
  zero := rfl
  succ _ := rfl
  wk _ p := Parallel.shift.form p
  inst h p x := (Parallel.single h x).form p
  advance p := Parallel.advance.form p
  choice := translate_choice
  equal := translate_equal
  defining := reduced_equation

theorem normalize {H : List (Form Γ)} {p : Form Γ} (d : Low.Derive .recursion H p) :
    Derive (H.map translate) (translate p) :=
  normalizer.transfer d

end Idempotent_Ultrafilters.Higher.Lambda.Strict
