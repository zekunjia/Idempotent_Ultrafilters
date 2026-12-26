module

public import Idempotent_Ultrafilters.LambdaBareAdd

/-! # Number cases and branching in recursion-only chains -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

namespace Chain

variable (C)

def pred (i : C.Num) := C.loop C.zero (fun j _ => j) i

@[simp] theorem pred_zero : C.pred C.zero = C.zero := C.loop_zero ..

@[simp] theorem pred_succ (i : C.Num) : C.pred (C.succ i) = i :=
  C.loop_succ _ (f := fun j _ => j) Poly.last.wk _

theorem cases_num (x : C.Num) : x = C.zero ∨ ∃ i, x = C.succ i := by
  let b := C.tab C.pred
  have ev (x : C.Num) : apply C b x = C.pred x :=
    Poly.eval (u := C.pred)
      (Poly.loop (f := fun _ j _ => j) (.const _) Poly.last.wk Poly.last) x
  obtain ⟨s,hs⟩ := embed_surjective C R b
  let e : Assignment C.tower [R] := Assignment.cons s C.emptyAssignment
  let p : Form [N,R] := (.eq (.var .zero) .zero : Form _).or
    (.eq (.var .zero) (.succ (.app (.var (.succ .zero)) (.var .zero))))
  have q : QF p := .imp (.imp (.eq _ _) .bot) (.eq _ _)
  have d : C.Holds e (inductionScheme p) := proof (inductible_scheme q) (by simp)
  have z : C.Holds e (p.inst .zero) := holds_or.mpr (.inl (holds_eq.mpr rfl))
  have st : C.Holds e (.all N (.imp p (p.subst advance))) := by
    apply holds_all.mpr
    intro a
    refine holds_imp.mpr fun _ => holds_or.mpr (.inr ?_)
    change C.Holds (Assignment.cons a e) (.eq (.succ (.var .zero))
      (.succ (.app (.var (.succ .zero)) (.succ (.var .zero)))))
    rw [holds_eq,val_succ,val_succ,val_app,val_succ]
    change C.succ (embed C a) = C.succ (apply C (embed C s) (C.succ (embed C a)))
    rw [hs,ev,pred_succ]
  obtain ⟨v,rfl⟩ := embed_surjective C N x
  rcases holds_or.mp (holds_all.mp (holds_imp.mp (holds_imp.mp d z) st) v) with h|h
  · exact .inl (holds_eq.mp h)
  rw [holds_eq,val_succ] at h
  exact .inr ⟨_,h⟩

theorem plus_eq_zero (x y : C.Num) : C.plus x y = C.zero ↔ x = C.zero ∧ y = C.zero := by
  rcases C.cases_num y with rfl|⟨i,rfl⟩
  · simp
  rw [plus_succ]
  simp only [C.succ_ne_zero,and_false]

def branch (x a b : C.Num) := C.loop a (fun _ _ => b) x

@[simp] theorem branch_zero (a b : C.Num) : C.branch C.zero a b = a := C.loop_zero ..

theorem branch_nonzero {x : C.Num} (h : x ≠ C.zero) (a b : C.Num) : C.branch x a b = b := by
  obtain ⟨i,rfl⟩ := (C.cases_num x).resolve_left h
  exact C.loop_succ _ (f := fun _ _ => b) (.const _) _

end Chain

theorem Poly.pred {x : Args C Γ → C.Num} (hx : Poly C Γ x) :
    Poly C Γ fun v => C.pred (x v) :=
  Poly.loop (f := fun _ j _ => j) (.const _) Poly.last.wk hx

theorem Poly.branch {x a b : Args C Γ → C.Num}
    (hx : Poly C Γ x) (ha : Poly C Γ a) (hb : Poly C Γ b) :
    Poly C Γ fun v => C.branch (x v) (a v) (b v) :=
  Poly.loop (f := fun v _ _ => b v) ha hb.wk.wk hx

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
