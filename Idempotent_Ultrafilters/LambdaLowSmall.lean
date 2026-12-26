module

public import Idempotent_Ultrafilters.LambdaLowLink

/-!
# Extensionality at the quantified sorts

Agreement at each thread need not have a common starting stage. Truth of
the universal formula in the diagram supplies the required uniformity.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

open Henkin Filter

variable {rules : ArithmeticRules}

variable {C : Diagram (logic rules)} {σ : Ty}

theorem Seen.ext (s : Small σ) (t : Small (σ ⇒ₜ N))
    {f g : Thread C.tower (σ ⇒ₜ N)}
    (h : ∀ x, Seen C (f.app x) (g.app x)) : Seen C f g := by
  let e : Assignment C.tower [σ ⇒ₜ N, σ ⇒ₜ N] :=
    Assignment.cons f (Assignment.cons g (fun v => nomatch v : Assignment C.tower []))
  have d : C.Holds e (Equal (σ ⇒ₜ N) (.var .zero) (.var (.succ .zero))) := by
    rw [Equal, Diagram.holds_all s]
    exact fun x => (h x).test
  simp only [Diagram.Holds, Equal.subst] at d
  exact d.mono fun _ a => Observe.of_small t a

namespace Link

variable {x y : Thread C.tower σ}

theorem iff_seen (s : Small σ) : Link C σ x y ↔ Seen C x y := by
  induction σ with
  | N => rw [Link]
  | arr σ τ ih _ =>
    have low : Small σ ∧ τ = N := by
      rcases s with h | h | h
      · cases h
      · cases h
        exact ⟨.inl rfl,rfl⟩
      · cases h
        exact ⟨.inr (.inl rfl),rfl⟩
    obtain ⟨a,rfl⟩ := low
    rw [Link]
    constructor
    · intro h
      apply Seen.ext a s
      intro z
      exact h z z ((ih a).mpr (.refl z))
    · intro h i j d
      exact (h.fn i).trans (((ih a).mp d).arg y)

theorem of_small (s : Small σ) (x : Thread C.tower σ) : Link C σ x x :=
  (iff_seen s).mpr (.refl x)

theorem seen (h : Link C σ x y) (s : Small σ) : Seen C x y := (iff_seen s).mp h

end Link

end Idempotent_Ultrafilters.Higher.Lambda.Low
