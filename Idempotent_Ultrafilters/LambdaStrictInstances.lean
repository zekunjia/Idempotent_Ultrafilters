module

public import Idempotent_Ultrafilters.LambdaStrictParallel

/-! # Substitutions for instantiation, induction and choice -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

theorem seed_var {v : Var Γ σ} {w : Var Δ σ} {r : Subst Γ Δ} (h : r v = .var w) :
    Along r (seed v) (run (.var w) seed) := by
  rw [run_var]
  exact seed_related h

namespace Parallel

theorem shift : Parallel (Strict.shift (Γ := Γ) (σ := σ)) Strict.shift :=
  ⟨Map.shift,fun _ => seed_var rfl⟩

theorem single (s : Small σ) (x : Term Γ σ) :
    Parallel (Subst.single (reduce x)) (Subst.single x) := by
  refine ⟨Map.single (reduce_fit s),?_⟩
  intro τ v
  cases v with
  | succ v => exact seed_var rfl
  | zero =>
    have k := Match.run seed_match x
    have w : Agrees (Subst.single (reduce x)) (.var .zero) (reduce x) :=
      ⟨.var s _,reduce_fit s⟩
    rcases s with rfl|rfl|rfl
    · exact k.replaceN Map.id w
    · exact k.replaceR Map.id w
    · exact k.replaceF Map.id w

theorem advance : Parallel (Lambda.advance (Γ := Γ)) Lambda.advance := by
  constructor
  · intro τ v s
    cases v with
    | zero => exact .succ (.var s _)
    | succ v => exact .var s _
  intro τ v
  cases v with
  | succ v => exact seed_var rfl
  | zero =>
    exact (Match.run seed_match (Γ := N::Γ) (Term.succ (.var .zero))).replaceN Map.id
      (q := Lambda.advance) (a := .var .zero) ⟨.var (.inl rfl) _,.succ (.var (.inl rfl) _)⟩

theorem choose : Parallel (Lambda.choose (Γ := Γ) R) (Lambda.choose R) := by
  constructor
  · intro τ v s
    match v with
    | .zero => exact .app (.inr rfl) (.var (.inr (.inr rfl)) _) (.var (.inr (.inl rfl)) _)
    | .succ .zero | .succ (.succ _) => exact .var s _
  intro τ v
  match v with
  | .zero =>
    let f := Term.app (.var (.succ .zero)) (.var .zero) (Γ := R::F::Γ) (σ := R) (τ := N)
    refine (Match.run seed_match f).replaceN Map.id
      (q := Lambda.choose R) (a := .var .zero) ⟨.var (.inl rfl) _,?_⟩
    exact Conv.app (.inr rfl) (.var (.inr (.inr rfl)) _)
      (Conv.eta (.inl rfl) (f := .var .zero) (.var (.inr (.inl rfl)) _)).symm
  | .succ .zero | .succ (.succ _) => exact seed_var rfl

end Parallel

end Idempotent_Ultrafilters.Higher.Lambda.Strict
