module

public import Idempotent_Ultrafilters.LambdaForm
public import Mathlib.Tactic.DeriveCountable

/-!
# Countability of typed syntax

The function constants are indexed by actual numerical functions and
proofs of primitive recursiveness. Their graphs belong to a countable
set of predicates. Bundling each function with its proof therefore
gives a countable alphabet, despite the unrestricted size of the
ambient function type.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

deriving instance Countable for Ty, Var

private theorem prim_countable (α : Type) [Primcodable α] :
    Countable {f : α → ℕ // Primrec f} := by
  let graph : {f : α → ℕ // Primrec f} → {p : α × ℕ → Prop // A p} :=
    fun f => ⟨_,Fn.prim f.property⟩
  have : Countable {p : α × ℕ → Prop // A p} := A.countable (α × ℕ)
  apply Function.Injective.countable (f := graph)
  intro f g e
  apply Subtype.ext
  funext x
  have he := congrFun (congrArg Subtype.val e) (x,g.val x)
  exact Eq.mpr he rfl

private instance : Countable {f : ℕ → ℕ // Primrec f} := prim_countable ℕ

private instance : Countable {f : ℕ → ℕ → ℕ // Primrec₂ f} := by
  let un : {f : ℕ → ℕ → ℕ // Primrec₂ f} → {g : ℕ × ℕ → ℕ // Primrec g} :=
    fun f => ⟨Function.uncurry f.val,f.property⟩
  have := prim_countable (ℕ × ℕ)
  apply Function.Injective.countable (f := un)
  intro f g e
  exact Subtype.ext (funext fun x => funext fun y => congrFun (congrArg Subtype.val e) (x,y))

/-- The same indexed tree with bundled numerical constants. -/
private inductive Tree : Ctx → Ty → Type
  | var {Γ σ} (v : Var Γ σ) : Tree Γ σ
  | app {Γ σ τ} (f : Tree Γ (σ ⇒ₜ τ)) (x : Tree Γ σ) : Tree Γ τ
  | lam {Γ σ τ} (body : Tree (σ :: Γ) τ) : Tree Γ (σ ⇒ₜ τ)
  | zero {Γ} : Tree Γ N
  | succ {Γ} (n : Tree Γ N) : Tree Γ N
  | prim {Γ} (f : {f : ℕ → ℕ // Primrec f}) : Tree Γ R
  | bin {Γ} (f : {f : ℕ → ℕ → ℕ // Primrec₂ f}) : Tree Γ (N ⇒ₜ R)
  | recursor {Γ} (a : Tree Γ N) (f : Tree Γ (N ⇒ₜ R)) (n : Tree Γ N) : Tree Γ N
  deriving Countable

private def tree : {Γ : Ctx} → {σ : Ty} → Term Γ σ → Tree Γ σ
  | _, _, .var v => .var v
  | _, _, .app f x => .app (tree f) (tree x)
  | _, _, .lam t => .lam (tree t)
  | _, _, .zero => .zero
  | _, _, .succ n => .succ (tree n)
  | _, _, .prim h => .prim ⟨_,h⟩
  | _, _, .bin h => .bin ⟨_,h⟩
  | _, _, .recursor a f n => .recursor (tree a) (tree f) (tree n)

private def read : {Γ : Ctx} → {σ : Ty} → Tree Γ σ → Term Γ σ
  | _, _, .var v => .var v
  | _, _, .app f x => .app (read f) (read x)
  | _, _, .lam t => .lam (read t)
  | _, _, .zero => .zero
  | _, _, .succ n => .succ (read n)
  | _, _, .prim f => .prim f.property
  | _, _, .bin f => .bin f.property
  | _, _, .recursor a f n => .recursor (read a) (read f) (read n)

instance (Γ : Ctx) (σ : Ty) : Countable (Term Γ σ) := by
  have inv : Function.LeftInverse read (tree (Γ := Γ) (σ := σ)) := by
    intro t
    induction t <;> simp_all only [tree,read]
  exact inv.injective.countable

deriving instance Countable for Form

theorem countable_requests : Countable (Σ Γ : Ctx, Σ σ : Ty, Form (σ :: Γ)) :=
  inferInstance

end Idempotent_Ultrafilters.Higher.Lambda
