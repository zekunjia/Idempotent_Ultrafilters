module

public import Idempotent_Ultrafilters.FcSyntax
public import Mathlib.Computability.PartrecCode
public import Mathlib.Tactic.DeriveCountable

/-! # Countability of typed combinator syntax -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Encodable Ty

deriving instance Countable for Ty, Var

/-- Decoding a tuple before applying the function gives a computable
unary map. The values at codes of tuples recover the original constant. -/
private instance (k : ℕ) : Countable {f : Args k → ℕ // Primrec f} := by
  let unary : {f : Args k → ℕ // Primrec f} → {g : ℕ → ℕ // Computable g} :=
    fun f => ⟨_,(Primrec.option_casesOn (Primrec.decode (α := Args k)) (Primrec.const 0)
      (f.property.comp Primrec.snd).to₂).to_comp⟩
  apply Function.Injective.countable (f := unary)
  intro f g e
  refine Subtype.ext (funext fun x => ?_)
  simpa [unary] using congrFun (congrArg Subtype.val e) (encode x)

/-- A bundled alphabet keeps the countable operation symbols together
with their certificates. -/
private inductive Code (Γ : Ctx) : Ty → Type where
  | var {t} (v : Var Γ t) : Code Γ t
  | num (a : ℕ) : Code Γ N
  | prim (k : ℕ) (f : {f : Args k → ℕ // Primrec f}) : Code Γ (low (k+1))
  | recursor : Code Γ (arr 0 (arr 2 R))
  | K {u : Ty} (r t : ℕ) (h : u = arr r (arr t (low r))) : Code Γ u
  | S {u : Ty} (k : ℕ) (h : u = arr (k+2) (arr 1 (low (k+1)))) : Code Γ u
  | app (n : ℕ) (t : Ty) (f : Code Γ (arr n t)) (x : Code Γ (low n)) : Code Γ t
  deriving Countable

variable {Γ : Ctx}

private def read : {t : Ty} → Code Γ t → Term Γ t
  | _, .var v => .var v
  | _, .num n => .num n
  | _, .prim k f => .prim k f.val f.property
  | _, .recursor => .recursor
  | _, .K r t h => h.symm ▸ Term.K r t
  | _, .S k h => h.symm ▸ Term.S k
  | _, .app n t f x => .app n t (read f) (read x)

instance (Γ : Ctx) (t : Ty) : Countable (Term Γ t) := by
  apply Function.Surjective.countable (f := read)
  intro a
  induction a with
  | var v => exact ⟨.var v,rfl⟩
  | num n => exact ⟨.num n,rfl⟩
  | prim k f h => exact ⟨.prim k ⟨f,h⟩,rfl⟩
  | recursor => exact ⟨.recursor,rfl⟩
  | K r t => exact ⟨.K r t rfl,rfl⟩
  | S k => exact ⟨.S k rfl,rfl⟩
  | app n t f x hf hx =>
    obtain ⟨u,rfl⟩ := hf
    obtain ⟨v,rfl⟩ := hx
    exact ⟨.app n t u v,rfl⟩

deriving instance Countable for Form

theorem countable_requests : Countable (Σ Γ : Ctx, Σ σ : Ty, Form (σ :: Γ)) := inferInstance

end Idempotent_Ultrafilters.Higher.Fc
