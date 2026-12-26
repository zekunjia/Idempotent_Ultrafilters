module

public import Idempotent_Ultrafilters.ArithmeticModulusCompile

/-!
# A uniform numerical modulus for a quantifier-free arithmetic matrix

Every occurrence of the distinguished oracle contributes one binary
response. Reading parameters costs no responses to that oracle. The
bound is built only from numerical parameters, primitive recursive
operations and applications of the other oracle parameters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus

variable {Γ : Ctx} {ι : Type}

/-- Every class closed under primitive recursive composition and calls
to the parameter oracles contains the values of these parameter terms. -/
theorem value_relative (t : Code Γ) (γ : ι → Env Γ) (P : (ι → ℕ) → Prop)
    (hz : P (fun _ => 0))
    (hn : ∀ v : Var Γ N, P (fun a => γ a v))
    (hu : ∀ {f : ℕ → ℕ} {x : ι → ℕ}, Primrec f → P x → P (fun a => f (x a)))
    (hb : ∀ {f : ℕ → ℕ → ℕ} {x y : ι → ℕ}, Primrec₂ f → P x → P y →
      P (fun a => f (x a) (y a)))
    (hr : ∀ (v : Var Γ R) {i : ι → ℕ}, P i → P (fun a => (γ a v : ℕ → ℕ) (i a))) :
    P (fun a => value t (γ a)) := by
  obtain ⟨t,h⟩ := t
  change P (fun a => eval t (γ a))
  induction h with
  | var v => exact hn v
  | zero => exact hz
  | succ _ ih => exact hu Primrec.succ ih
  | prim h _ ih => exact hu h ih
  | bin h _ _ ih jh => exact hb h ih jh
  | read v _ ih => exact hr v ih

theorem value_primrec [Primcodable ι] (t : Code Γ) (γ : ι → Env Γ)
    (hn : ∀ v : Var Γ N, Primrec (β := ℕ) (fun a => γ a v))
    (hr : ∀ v : Var Γ R, Primrec₂ (σ := ℕ) (fun a (i : ℕ) => (γ a v : ℕ → ℕ) i)) :
    Primrec (fun a => value t (γ a)) :=
  value_relative t γ Primrec (Primrec.const 0) hn
    (fun h h' => h.comp h') (fun h h' h'' => h.comp h' h'')
    (fun v {_} h => (hr v).comp Primrec.id h)

theorem Dialog.route_answers {α : Type} {n : ℕ} (d : Dialog Γ α n)
    (γ : Env Γ) (x : ℕ → ℕ) (j : Fin n) :
    d.answers γ x j = Decidable.decide (x ((d.route γ (d.answers γ x))[j.val]'(by
      rw [Dialog.route_length]; exact j.isLt)) ≠ 0) := by
  induction d with
  | leaf => exact Fin.elim0 j
  | ask i d ih =>
    cases j using Fin.cases with
    | zero => simp only [answers,Fin.cons_zero,route,Fin.val_zero,List.getElem_cons_zero]; rfl
    | succ j =>
      simp only [answers,Fin.cons_zero,Fin.cons_succ,route,Fin.val_succ,List.getElem_cons_succ]
      exact ih _ j

/-- A leaf contains a matrix in the remaining parameters. Its evaluation
after binary playback decides the original matrix. The same tree supplies
the prefix bound, and the largest query over all reply strings realizes it. -/
theorem finite_queries {p : Form (R::Γ)} (q : QF p) (h : Arithmetic p) :
    ∃ d : Dialog Γ (Matrix Γ) (count p 0), ∀ (γ : Env Γ),
      (Set.range (d.answers γ)).ncard ≤ 2 ^ count p 0 ∧
      (∀ a, (d.route γ a).length = count p 0) ∧
      IsGreatest (Set.range (fun a => (d.route γ a).foldr max 0)) (value d.peak γ) ∧
      (∀ x : ℕ → ℕ, (∀ i, x i ≤ 1) →
        (holds (d.playback (d.answers γ x)).val γ ↔ holds p (cons (σ := R) γ x))) ∧
      ∀ x y : ℕ → ℕ, (∀ i, x i ≤ 1) → (∀ i, y i ≤ 1) →
        (∀ i < value d.peak γ + 1, x i = y i) →
        (holds p (cons (σ := R) γ x) ↔ holds p (cons (σ := R) γ y)) := by
  obtain ⟨d,e⟩ := matrix q h
  refine ⟨d,fun γ => ⟨d.answers_bound γ,d.route_length γ,
    ⟨d.route_max γ,?_⟩,?_,?_⟩⟩
  · rintro _ ⟨a,rfl⟩
    exact d.route_le γ a
  · intro x hx
    rw [Dialog.playback_answers]
    exact e γ x hx
  · intro x y hx hy eq
    rw [← e γ x hx,← e γ y hy,d.run_congr γ x y eq]

theorem primrec_modulus [Primcodable ι] {p : Form (R::Γ)} (q : QF p) (h : Arithmetic p)
    (γ : ι → Env Γ)
    (hn : ∀ v : Var Γ N, Primrec (β := ℕ) (fun a => γ a v))
    (hr : ∀ v : Var Γ R, Primrec₂ (σ := ℕ) (fun a (i : ℕ) => (γ a v : ℕ → ℕ) i)) :
    ∃ l : ι → ℕ, Primrec l ∧ ∀ (a : ι) (x y : ℕ → ℕ),
      (∀ i, x i ≤ 1) → (∀ i, y i ≤ 1) → (∀ i < l a + 1, x i = y i) →
      (holds p (cons (σ := R) (γ a) x) ↔ holds p (cons (σ := R) (γ a) y)) := by
  obtain ⟨d,e⟩ := finite_queries q h
  exact ⟨_,value_primrec d.peak γ hn hr,fun a => (e (γ a)).2.2.2.2⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus
