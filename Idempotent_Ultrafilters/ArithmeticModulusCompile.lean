module

public import Idempotent_Ultrafilters.ArithmeticModulusPeak

/-! # Compilation of arithmetic matrices into finite binary dialogues -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus

variable {Γ : Ctx}

theorem term {t : Term (R::Γ) N} (h : ArTerm t) :
    ∃ d : Dialog Γ (Code Γ) (uses t 0),
      ∀ (γ : Env Γ) (x : ℕ → ℕ), (∀ i, x i ≤ 1) →
        value (d.run γ x) γ = eval t (cons (σ := R) γ x) := by
  induction h with
  | var v =>
    cases v with
    | succ v => exact ⟨.leaf ⟨.var v,.var v⟩,fun _ _ _ => rfl⟩
  | zero => exact ⟨.leaf ⟨.zero,.zero⟩,fun _ _ _ => rfl⟩
  | succ _ ih =>
    obtain ⟨d,e⟩ := ih
    refine ⟨d.map (fun i => ⟨.succ i.val,.succ i.property⟩),fun γ x b => ?_⟩
    erw [Dialog.run_map]
    exact congrArg Nat.succ (e γ x b)
  | @prim f h _ _ ih =>
    obtain ⟨d,e⟩ := ih
    refine ⟨d.map (fun i => ⟨.app (.prim h) i.val,.prim h i.property⟩),fun γ x b => ?_⟩
    erw [Dialog.run_map]
    exact congrArg f (e γ x b)
  | @bin f h _ _ _ _ ih jh =>
    obtain ⟨d,e⟩ := ih
    obtain ⟨d',e'⟩ := jh
    refine ⟨Dialog.join (fun i j => ⟨.app (.app (.bin h) i.val) j.val,
      .bin h i.property j.property⟩) d' d,fun γ x b => ?_⟩
    erw [Dialog.run_join]
    exact congrArg₂ f (e γ x b) (e' γ x b)
  | read v _ ih =>
    obtain ⟨d,e⟩ := ih
    cases v with
    | zero =>
      exact ⟨d.query,fun γ x b => (d.run_query γ x b).trans (congrArg x (e γ x b))⟩
    | succ v =>
      refine ⟨d.map (fun i => ⟨.app (.var v) i.val,.read v i.property⟩),fun γ x b => ?_⟩
      erw [Dialog.run_map]
      exact congrArg (γ v : ℕ → ℕ) (e γ x b)

theorem matrix {p : Form (R::Γ)} (q : QF p) (h : Arithmetic p) :
    ∃ d : Dialog Γ (Matrix Γ) (count p 0),
      ∀ (γ : Env Γ) (x : ℕ → ℕ), (∀ i, x i ≤ 1) →
        (holds (d.run γ x).val γ ↔ holds p (cons (σ := R) γ x)) := by
  induction q with
  | bot => exact ⟨.leaf ⟨.bot,.bot,.bot⟩,fun _ _ _ => Iff.rfl⟩
  | eq s t =>
    cases h with
    | eq l r =>
      obtain ⟨d,e⟩ := term l
      obtain ⟨d',e'⟩ := term r
      refine ⟨Dialog.join (fun i j => ⟨.eq i.val j.val,.eq _ _,.eq i.property j.property⟩)
        d' d,fun γ x b => ?_⟩
      erw [Dialog.run_join]
      exact iff_of_eq (congrArg₂ Eq (e γ x b) (e' γ x b))
  | and _ _ ih jh =>
    cases h with
    | and l r =>
      obtain ⟨d,e⟩ := ih l
      obtain ⟨d',e'⟩ := jh r
      refine ⟨Dialog.join (fun i j => ⟨.and i.val j.val,.and i.property.1 j.property.1,
        .and i.property.2 j.property.2⟩) d' d,fun γ x b => ?_⟩
      erw [Dialog.run_join]
      exact and_congr (e γ x b) (e' γ x b)
  | imp _ _ ih jh =>
    cases h with
    | imp l r =>
      obtain ⟨d,e⟩ := ih l
      obtain ⟨d',e'⟩ := jh r
      refine ⟨Dialog.join (fun i j => ⟨.imp i.val j.val,.imp i.property.1 j.property.1,
        .imp i.property.2 j.property.2⟩) d' d,fun γ x b => ?_⟩
      erw [Dialog.run_join]
      exact imp_congr (e γ x b) (e' γ x b)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus
