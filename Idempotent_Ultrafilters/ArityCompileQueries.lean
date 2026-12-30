module

public import Idempotent_Ultrafilters.ArityCompileFullTerm

/-! # Finite dialogues for matrices containing arbitrary program applications -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.VectorArithmetic

open Modulus

variable {Γ : Ctx}

private theorem ordinary {p : Form Γ} (q : QF p) (hp : VectorArithmetic p) :
    ∃ b : Form Γ, QF b ∧ Arithmetic b ∧ (∀ γ : Env Γ, holds b γ ↔ holds p γ) ∧
      ∀ v : Var Γ R, count b (slot v) = count p (slot v) := by
  induction q with
  | eq x y =>
    cases hp with
    | eq r s =>
      obtain ⟨b,f,a,d⟩ := Arity.ordinary r
      obtain ⟨c,g,z,e⟩ := Arity.ordinary s
      refine ⟨_,.eq b c,.eq f g,fun γ => ?_,fun v => ?_⟩
      · rw [holds,holds,a,z]
      · rw [count,count,d,e]
  | bot => exact ⟨_,.bot,.bot,fun _ => Iff.rfl,fun _ => rfl⟩
  | imp _ _ i j =>
    cases hp with
    | imp r s =>
      obtain ⟨b,u,f,a,d⟩ := i r
      obtain ⟨c,w,g,z,e⟩ := j s
      exact ⟨_,.imp u w,.imp f g,fun γ => imp_congr (a γ) (z γ),fun v => by rw [count,count,d,e]⟩
  | and _ _ i j =>
    cases hp with
    | and r s =>
      obtain ⟨b,u,f,a,d⟩ := i r
      obtain ⟨c,w,g,z,e⟩ := j s
      exact ⟨_,.and u w,.and f g,fun γ => and_congr (a γ) (z γ),fun v => by rw [count,count,d,e]⟩

/-- The number of binary responses is exactly the syntactic occurrence
count of the distinguished input, before any transformation of the calls. -/
theorem finite_queries {p : Form (R::Γ)} (q : QF p) (h : VectorArithmetic p) :
    ∃ d : Dialog Γ (Matrix Γ) (count p 0), ∀ (γ : Env Γ),
      (Set.range (d.answers γ)).ncard ≤ 2 ^ count p 0 ∧
      (∀ a, (d.route γ a).length = count p 0) ∧
      IsGreatest (Set.range (fun a => (d.route γ a).foldr max 0)) (value d.peak γ) ∧
      (∀ x : ℕ → ℕ, (∀ i, x i ≤ 1) →
        (holds (d.playback (d.answers γ x)).val γ ↔ holds p (cons (σ := R) γ x))) ∧
      ∀ x y : ℕ → ℕ, (∀ i, x i ≤ 1) → (∀ i, y i ≤ 1) →
        (∀ i < value d.peak γ + 1, x i = y i) →
        (holds p (cons (σ := R) γ x) ↔ holds p (cons (σ := R) γ y)) := by
  obtain ⟨b,f,a,e,g⟩ := ordinary q h
  have r : count b 0 = count p 0 := g .zero
  rw [← r]
  obtain ⟨d,z⟩ := Modulus.finite_queries f a
  refine ⟨d,fun γ => ?_⟩
  obtain ⟨m,n,t,k,u⟩ := z γ
  exact ⟨m,n,t,fun x hx => (k x hx).trans (e _),
    fun x y hx hy c => (e _).symm.trans ((u x y hx hy c).trans (e _))⟩

theorem primrec_modulus {ι : Type} [Primcodable ι] {p : Form (R::Γ)} (q : QF p)
    (h : VectorArithmetic p) (γ : ι → Env Γ)
    (hn : ∀ v : Var Γ N, Primrec (β := ℕ) (fun a => γ a v))
    (hr : ∀ v : Var Γ R, Primrec₂ (σ := ℕ) (fun a (i : ℕ) => (γ a v : ℕ → ℕ) i)) :
    ∃ l : ι → ℕ, Primrec l ∧ ∀ (a : ι) (x y : ℕ → ℕ),
      (∀ i, x i ≤ 1) → (∀ i, y i ≤ 1) → (∀ i < l a + 1, x i = y i) →
      (holds p (cons (σ := R) (γ a) x) ↔ holds p (cons (σ := R) (γ a) y)) := by
  obtain ⟨d,e⟩ := finite_queries q h
  exact ⟨_,value_primrec d.peak γ hn hr,fun a => (e (γ a)).2.2.2.2⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.VectorArithmetic
