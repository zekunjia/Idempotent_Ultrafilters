module

public import Idempotent_Ultrafilters.KleeneNumbering

/-! # Finite argument lists in the type-two computation rules

All argument lists are read from the front. The permutation scheme can
be implemented by projections and compositions; universal calls can
also discard unused trailing arguments. The proofs preserve convergent
computations and do not assume that the universal evaluator is total.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Kleene

variable {D : ℕ → Code} {F : (ℕ → ℕ) → ℕ} {α : ℕ → ℕ → ℕ}
  {c : Code} {v w : List ℕ} {r : ℕ}

theorem Eval.append (h : Eval D F α c v r) (w : List ℕ) :
    Eval D F α c (v ++ w) r := by
  induction h with
  | succ => exact .succ _ _
  | const => exact .const _ _
  | proj i v b he =>
    exact .proj _ _ _ ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).choose).trans he)
  | comp _ _ _ _ _ _ _ a b => exact .comp _ _ _ _ _ a b
  | zero _ _ _ _ _ a => exact .zero _ _ _ _ a
  | step _ _ _ _ _ _ _ _ a b => exact .step _ _ _ _ _ _ a b
  | oracle => exact .oracle _ _ _
  | query _ _ _ _ a => exact .query _ _ _ a
  | univ _ _ _ _ a => exact .univ _ _ _ a

def Code.route : List ℕ → Code → Code
  | [], t => t
  | i :: is, t => route is (.comp t (.proj (is.length + i)))

/-- Exact behavior of the compiler on a list of valid argument positions.
They need not be distinct or exhaustive. -/
theorem route_iff {is : List ℕ} (ok : List.Forall₂ (fun i a => v[i]? = some a) is w) :
    Eval D F α (Code.route is c) v r ↔ Eval D F α c (w ++ v) r := by
  induction ok generalizing c with
  | nil => rfl
  | @cons i a is xs hi rest ih =>
    have pos : (xs ++ v)[is.length + i]? = some a := by
      rw [rest.length_eq,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      exact hi
    rw [Code.route,ih]
    constructor
    · intro h
      cases h with
      | comp _ _ _ b _ p g =>
        have e : b = a := p.unique (.proj _ _ _ pos)
        exact e ▸ g
    · exact fun h => .comp _ _ _ _ _ (.proj _ _ _ pos) h

theorem Eval.select {is : List ℕ} (h : Eval D F α c w r)
    (ok : List.Forall₂ (fun i a => v[i]? = some a) is w) :
    Eval D F α (Code.route is c) v r :=
  (route_iff ok).mpr (h.append v)

/-- An arbitrary permutation of the numerical arguments can be chosen
once, before the input is known, even if the program uses S9. -/
theorem permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Code) :
    ∃ t : Code, ∀ (D : ℕ → Code) (F : (ℕ → ℕ) → ℕ) (α : ℕ → ℕ → ℕ)
      (v : Fin n → ℕ) (r : ℕ), Eval D F α c (List.ofFn (v ∘ σ)) r →
        Eval D F α t (List.ofFn v) r := by
  refine ⟨Code.route (List.ofFn fun i => (σ i).val) c,fun D F α v r h => h.select ?_⟩
  apply List.forall₂_of_length_eq_of_get
  · simp
  intro i hi hi'
  simp only [List.get_eq_getElem,List.getElem_ofFn,Function.comp_apply]
  rw [List.getElem?_eq_getElem (by simp)]
  simp

theorem Eval.call {e : ℕ} (h : Eval D F α (D e) v r) (unused : List ℕ) :
    Eval D F α .univ (e :: (v ++ unused)) r :=
  .univ _ _ _ (h.append unused)

/-- Rename the type-one slots. This changes neither numerical indices
nor the type-two functional. -/
def Code.rename (ρ : ℕ → ℕ) : Code → Code
  | .oracle i => .oracle (ρ i)
  | .comp g f => .comp (g.rename ρ) (f.rename ρ)
  | .prec f g => .prec (f.rename ρ) (g.rename ρ)
  | .query f => .query (f.rename ρ)
  | t => t

/-- The same renaming is used at every recursive universal call. -/
theorem Eval.rename {ρ : ℕ → ℕ} (h : Eval D F (α ∘ ρ) c v r) :
    Eval (Code.rename ρ ∘ D) F α (c.rename ρ) v r := by
  induction h with
  | succ => exact .succ _ _
  | const => exact .const _ _
  | proj i v b he => exact .proj _ _ _ he
  | comp _ _ _ _ _ _ _ a b => exact .comp _ _ _ _ _ a b
  | zero _ _ _ _ _ a => exact .zero _ _ _ _ a
  | step _ _ _ _ _ _ _ _ a b => exact .step _ _ _ _ _ _ a b
  | oracle i a l => exact .oracle (ρ i) a l
  | query _ _ _ _ a => exact .query _ _ _ a
  | univ _ _ _ _ a => exact .univ _ _ _ a

theorem rename_iff (ρ : Equiv.Perm ℕ) :
    Eval (Code.rename ρ ∘ D) F α (c.rename ρ) v r ↔ Eval D F (α ∘ ρ) c v r := by
  refine ⟨fun h => ?_,Eval.rename⟩
  have cancel (t : Code) : (t.rename ρ).rename ρ.symm = t := by
    induction t <;> simp_all only [Code.rename,Equiv.symm_apply_apply]
  have e : (α ∘ ρ) ∘ ρ.symm = α := funext fun i => congrArg α (ρ.apply_symm_apply i)
  have g := Eval.rename (α := α ∘ ρ) (ρ := ρ.symm) (e.symm ▸ h :
    Eval (Code.rename ρ ∘ D) F ((α ∘ ρ) ∘ ρ.symm) (c.rename ρ) v r)
  have d : Code.rename ρ.symm ∘ (Code.rename ρ ∘ D) = D := funext fun i => cancel _
  rwa [d,cancel] at g

end Idempotent_Ultrafilters.Kleene
