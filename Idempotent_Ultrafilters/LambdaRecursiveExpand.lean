module

public import Idempotent_Ultrafilters.LambdaRecursive
public import Idempotent_Ultrafilters.LambdaFusion
public import Idempotent_Ultrafilters.LambdaProof

/-!
# Eliminating denotational function symbols from terms and formulas

Each unary or binary symbol is replaced by one fixed closed term, weakened to
the current context. Expansion commutes with simultaneous substitution. Its
correctness here is semantic: it preserves the interpretation in the arithmetic
spaces. No identification of different recursion programs is required, and
no claim is made that a derivation of an identity between indexed symbols is
a derivation between their chosen expansions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ : Ctx} {σ τ : Ty}

def Term.Unindexed : {Γ : Ctx} → {σ : Ty} → Term Γ σ → Prop
  | _, _, .var _ | _, _, .zero => True
  | _, _, .prim _ | _, _, .bin _ => False
  | _, _, .succ x | _, _, .lam x => Unindexed x
  | _, _, .app f x => Unindexed f ∧ Unindexed x
  | _, _, .recursor a b n => Unindexed a ∧ Unindexed b ∧ Unindexed n

theorem RecOnly.unindexed {x : Term Γ σ} (h : RecOnly x) : x.Unindexed := by
  induction h with
  | zero | var => trivial
  | succ _ ih | curry _ ih => exact ih
  | recursion _ _ _ ih jh kh => exact ⟨ih, jh, kh⟩

/-- The same implementation of each symbol is used in all contexts.
The choice is an input to proof expansion, not an equation rule. -/
structure Expansion where
  unary : ∀ {f : ℕ → ℕ}, Primrec f →
    {t : Term [] R // RecOnly t ∧ ∀ (γ : ctx []) (i : ℕ), t.interp γ i = f i}
  binary : ∀ {f : ℕ → ℕ → ℕ}, Primrec₂ f →
    {t : Term [] (N ⇒ₜ R) // RecOnly t ∧ ∀ (γ : ctx []) (i j : ℕ), t.interp γ i j = f i j}

namespace Term

def inject (Γ : Ctx) (t : Term [] σ) : Term Γ σ :=
  t.rename (fun v => nomatch v)

private theorem inject_rename (t : Term [] σ) (ρ : Ren Γ Δ) :
    (inject Γ t).rename ρ = inject Δ t := by
  rw [inject, inject, rename_rename]
  congr 1
  funext _ v
  exact nomatch v

private theorem inject_subst (t : Term [] σ) (ρ : Subst Γ Δ) :
    (inject Γ t).subst ρ = inject Δ t := by
  rw [inject, rename_subst, ← subst_id (inject Δ t), inject, rename_subst]
  congr 1
  funext _ v
  exact nomatch v

private theorem interp_inject (t : Term [] σ) (γ : ctx Γ) :
    (inject Γ t).interp γ = t.interp () :=
  t.interp_rename _ () γ (fun v => nomatch v)

variable (L : Expansion)

/-- Use the same closed realization of a symbol in every context. -/
noncomputable def expand : {Γ : Ctx} → {σ : Ty} → Term Γ σ → Term Γ σ
  | _, _, .var v => .var v
  | _, _, .zero => .zero
  | _, _, .succ x => .succ x.expand
  | _, _, .app f x => .app f.expand x.expand
  | _, _, .lam x => .lam x.expand
  | _, _, .recursor a b n => .recursor a.expand b.expand n.expand
  | Γ, _, .prim h => inject Γ (L.unary h).val
  | Γ, _, .bin h => inject Γ (L.binary h).val

theorem expand_unindexed (x : Term Γ σ) : (x.expand L).Unindexed := by
  induction x with
  | var | zero => trivial
  | succ _ ih | lam _ ih => exact ih
  | app _ _ ih jh => exact ⟨ih, jh⟩
  | recursor _ _ _ ih jh kh => exact ⟨ih, jh, kh⟩
  | @prim Γ f h =>
    exact ((L.unary h).property.1.rename (Δ := Γ) (fun v => nomatch v)).unindexed
  | @bin Γ f h =>
    exact ((L.binary h).property.1.rename (Δ := Γ) (fun v => nomatch v)).unindexed

theorem expand_of_unindexed {x : Term Γ σ} (h : x.Unindexed) : (x.expand L) = x := by
  induction x with
  | var | zero => rfl
  | prim | bin => exact False.elim h
  | succ _ ih | lam _ ih => rw [expand, ih h]
  | app _ _ ih jh => rw [expand, ih h.1, jh h.2]
  | recursor _ _ _ ih jh kh => rw [expand, ih h.1, jh h.2.1, kh h.2.2]

@[simp] theorem interp_expand (x : Term Γ σ) : (x.expand L).interp = x.interp := by
  induction x with
  | var | zero => rfl
  | succ _ ih | lam _ ih => rw [expand, interp, interp, ih]
  | app _ _ ih jh => rw [expand, interp, interp, ih, jh]
  | recursor _ _ _ ih jh kh => rw [expand, interp, interp, ih, jh, kh]
  | prim h =>
    apply Arith.Map.ext
    intro γ
    rw [expand, interp_inject]
    exact Ty.ext (fun i => (L.unary h).property.2 () i)
  | bin h =>
    apply Arith.Map.ext
    intro γ
    rw [expand, interp_inject]
    exact Ty.ext (fun i => Ty.ext (fun j => (L.binary h).property.2 () i j))

theorem expand_rename (x : Term Γ σ) (ρ : Ren Γ Δ) :
    ((x.rename ρ).expand L) = (x.expand L).rename ρ := by
  induction x generalizing Δ with
  | var | zero => rfl
  | prim | bin => exact (inject_rename _ ρ).symm
  | succ _ ih | lam _ ih => rw [rename, expand, expand, rename, ih]
  | app _ _ ih jh => rw [rename, expand, expand, rename, ih, jh]
  | recursor _ _ _ ih jh kh => rw [rename, expand, expand, rename, ih, jh, kh]

theorem expand_wk (x : Term Γ σ) : (x.wk (τ := τ)).expand L = (x.expand L).wk :=
  x.expand_rename L Var.succ

end Term

variable (L : Expansion)

noncomputable def Subst.expand (ρ : Subst Γ Δ) : Subst Γ Δ := fun v => ((ρ v).expand L)

theorem Subst.expand_lift (ρ : Subst Γ Δ) :
    @Eq (Subst (τ::Γ) (τ::Δ)) (expand L (lift ρ)) (lift (expand L ρ)) := by
  funext _ v
  cases v with
  | zero => rfl
  | succ v => exact (ρ v).expand_wk L

theorem Term.expand_subst (x : Term Γ σ) (ρ : Subst Γ Δ) :
    ((x.subst ρ).expand L) = (x.expand L).subst (Subst.expand L ρ) := by
  induction x generalizing Δ with
  | var | zero => rfl
  | prim | bin => exact (inject_subst _ (Subst.expand L ρ)).symm
  | succ _ ih => rw [subst, expand, expand, subst, ih]
  | lam _ ih => rw [subst, expand, expand, subst, ih, Subst.expand_lift]
  | app _ _ ih jh => rw [subst, expand, expand, subst, ih, jh]
  | recursor _ _ _ ih jh kh => rw [subst, expand, expand, subst, ih, jh, kh]

namespace Form

def Unindexed : {Γ : Ctx} → Form Γ → Prop
  | _, .eq x y => x.Unindexed ∧ y.Unindexed
  | _, .bot => True
  | _, .imp p q | _, .and p q => Unindexed p ∧ Unindexed q
  | _, .all _ p | _, .ex _ p => Unindexed p

noncomputable def expand : {Γ : Ctx} → Form Γ → Form Γ
  | _, .eq x y => .eq (x.expand L) (y.expand L)
  | _, .bot => .bot
  | _, .imp p q => .imp p.expand q.expand
  | _, .and p q => .and p.expand q.expand
  | _, .all σ p => .all σ p.expand
  | _, .ex σ p => .ex σ p.expand

theorem expand_unindexed (p : Form Γ) : (p.expand L).Unindexed := by
  induction p with
  | eq x y => exact ⟨x.expand_unindexed L, y.expand_unindexed L⟩
  | bot => trivial
  | imp _ _ ih jh | and _ _ ih jh => exact ⟨ih, jh⟩
  | all _ _ ih | ex _ _ ih => exact ih

theorem expand_of_unindexed {p : Form Γ} (h : p.Unindexed) : (p.expand L) = p := by
  induction p with
  | eq x y => rw [expand, Term.expand_of_unindexed L h.1, Term.expand_of_unindexed L h.2]
  | bot => rfl
  | imp _ _ ih jh | and _ _ ih jh => rw [expand, ih h.1, jh h.2]
  | all _ _ ih | ex _ _ ih => rw [expand, ih h]

@[simp] theorem holds_expand (p : Form Γ) (γ : ctx Γ) : (p.expand L).holds γ ↔ p.holds γ := by
  induction p with
  | eq x y => rw [expand, holds, holds, Term.interp_expand, Term.interp_expand]
  | bot => rfl
  | imp _ _ ih jh => exact imp_congr (ih γ) (jh γ)
  | and _ _ ih jh => exact and_congr (ih γ) (jh γ)
  | all _ _ ih => exact forall_congr' fun i => ih (γ,i)
  | ex _ _ ih => exact exists_congr fun i => ih (γ,i)

theorem expand_subst (p : Form Γ) (ρ : Subst Γ Δ) :
    ((p.subst ρ).expand L) = (p.expand L).subst (Subst.expand L ρ) := by
  induction p generalizing Δ with
  | eq x y => rw [subst, expand, expand, subst, Term.expand_subst, Term.expand_subst]
  | bot => rfl
  | imp _ _ ih jh | and _ _ ih jh => rw [subst, expand, expand, subst, ih, jh]
  | all _ _ ih | ex _ _ ih => rw [subst, expand, expand, subst, ih, Subst.expand_lift]

end Form

theorem Numerical.expand {p : Form Γ} (h : Numerical p) : Numerical (p.expand L) := by
  induction h with
  | eq => exact .eq _ _
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp ih jh
  | and _ _ ih jh => exact .and ih jh
  | all _ ih => exact .all ih
  | ex _ ih => exact .ex ih

theorem QF.expand {p : Form Γ} (h : QF p) : QF (p.expand L) := by
  induction h with
  | eq => exact .eq _ _
  | bot => exact .bot
  | imp _ _ ih jh => exact .imp ih jh
  | and _ _ ih jh => exact .and ih jh

noncomputable def defaultExpansion : Expansion where
  unary h := ⟨_,(RecOnly.unary [] h).choose_spec⟩
  binary h := ⟨_,(RecOnly.binary [] h).choose_spec⟩

end Idempotent_Ultrafilters.Higher.Lambda
