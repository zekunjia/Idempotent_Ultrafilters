module

public import Idempotent_Ultrafilters.LambdaInvariance

/-!
# Number-to-number choice in the typed lambda calculus

Read the input number at coordinate zero of a real. Choice on reals
then supplies a selecting functional, which can be restricted to the
constant real inputs by lambda abstraction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Henkin

variable {Γ : Ctx} {C : Chain} {e : Assignment C.tower Γ}

namespace Henkin.Chain

theorem holds_choice {t : Ty} {p : Form (N::t::Γ)} :
    C.Holds e (choice t p) ↔
      ((∀ i : Thread C.tower t, ∃ j : Thread C.tower N,
        C.Holds (Assignment.cons j (Assignment.cons i e)) p) →
      ∃ f : Thread C.tower (t ⇒ₜ N), ∀ i : Thread C.tower t,
        C.Holds (Assignment.cons (f.app i) (Assignment.cons i e)) p) := by
  simp only [choice,holds_imp,holds_all,holds_ex]
  apply imp_congr Iff.rfl
  refine exists_congr fun f => forall_congr' fun i => ?_
  rw [holds_subst]
  apply holds_congr
  intro σ v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

end Henkin.Chain

open Henkin.Chain

private def readZero : Subst (N::N::Γ) (N::R::Γ)
  | _, .zero => .var .zero
  | _, .succ .zero => .app (.var (.succ .zero)) .zero
  | _, .succ (.succ v) => .var (.succ (.succ v))

private theorem holds_readZero (p : Form (N::N::Γ)) (x : Thread C.tower R)
    (j : Thread C.tower N) :
    C.Holds (Assignment.cons j (Assignment.cons x e)) (p.subst readZero) ↔
    C.Holds (Assignment.cons j (Assignment.cons (x.app (e.eval .zero)) e)) p := by
  rw [holds_subst]
  apply holds_congr
  intro σ v
  match v with
  | .zero | .succ .zero => rfl
  | .succ (.succ _) => cases σ <;> rfl

theorem scalar_choice {p : Form (N::N::Γ)} (a : QF p) : Proves [] (choice N p) := by
  apply complete
  intro D d _
  rw [holds_choice]
  intro total
  have q := a.subst readZero
  have ac : Proves [] (choice R (p.subst readZero)) :=
    .ac _ q.numerical (.inr ⟨rfl,q⟩)
  have sel := holds_choice.mp (proof (e := d) ac (by simp))
  obtain ⟨u,hu⟩ := sel fun x => by
    obtain ⟨j,hj⟩ := total (x.app (d.eval .zero))
    exact ⟨j,(holds_readZero p x j).mpr hj⟩
  let v : Assignment D.tower [F] := Assignment.cons u D.emptyAssignment
  let k : Term [N,F] R := .lam (.var (.succ .zero))
  let t : Term [N,F] N := .app (.var (.succ .zero)) k
  refine ⟨v.eval t.lam,fun i => ?_⟩
  let x := Assignment.eval (Assignment.cons i v) k
  have xi : embed D (x.app (d.eval .zero)) = embed D i :=
    val_lam (e := Assignment.cons i v) (.var (.succ .zero)) (d.eval .zero)
  have ui : embed D ((v.eval t.lam).app i) = embed D (u.app x) :=
    val_lam (e := v) t i
  apply (holds_congr (cons_congr (cons_congr (fun _ => rfl) xi) ui.symm) p).mp
  exact (holds_readZero p x (u.app x)).mp (hu x)

end Idempotent_Ultrafilters.Higher.Lambda
