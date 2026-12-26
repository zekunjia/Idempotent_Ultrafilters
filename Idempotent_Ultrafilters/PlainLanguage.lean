module

public import Idempotent_Ultrafilters.Mixed

/-!
# Building parameter-free two-sorted definitions

The closure lemmas keep track of variable slots by sort. Every use of a
definition expands to a finite formula over equality, arithmetic and
membership, without any predicate for a family of subsets.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Mixed

variable {n r m s : ℕ}

def Term.liftBy (σ : Fin n → Fin m) : Term n → Term m
  | .var i => .var (σ i)
  | .zero => .zero
  | .one => .one
  | .add t u => .add (t.liftBy σ) (u.liftBy σ)
  | .mul t u => .mul (t.liftBy σ) (u.liftBy σ)

theorem Term.lift_eval (t : Term n) (σ : Fin n → Fin m) (a : Fin m → ℕ) :
    (t.liftBy σ).eval a = t.eval (a ∘ σ) := by
  induction t <;> simp [liftBy, eval, *]

def Atom.liftBy (σ : Fin n → Fin m) (τ : Fin r → Fin s) : Atom n r → Atom m s
  | .eq t u => .eq (t.liftBy σ) (u.liftBy σ)
  | .lt t u => .lt (t.liftBy σ) (u.liftBy σ)
  | .mem t i => .mem (t.liftBy σ) (τ i)
  | .same i j => .same (τ i) (τ j)

theorem Atom.lift_eval (a : Atom n r) (σ : Fin n → Fin m) (τ : Fin r → Fin s)
    (v : Tuple m s) :
    (a.liftBy σ τ).eval v ↔ a.eval (v.1 ∘ σ, v.2 ∘ τ) := by
  cases a <;> simp [liftBy, eval, Term.lift_eval]

def PlainRelation (P : Tuple n r → Prop) : Prop :=
  ∃ φ : Formula n r, φ.Plain ∧ ∀ v, P v ↔ φ.eval ∅ v

def shift (σ : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  push 0 (fun i => (σ i).succ)

theorem push_shift {α : Type} (σ : Fin n → Fin m) (a : Fin m → α) (x : α) :
    push x a ∘ shift σ = push x (a ∘ σ) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Formula.rename_plain {φ : Formula n r} (hp : φ.Plain)
    (σ : Fin n → Fin m) (τ : Fin r → Fin s) :
    PlainRelation fun v : Tuple m s => φ.eval ∅ (v.1 ∘ σ, v.2 ∘ τ) := by
  induction φ generalizing m s with
  | atom a =>
    exact ⟨.atom (a.liftBy σ τ), trivial, fun v => (a.lift_eval σ τ v).symm⟩
  | query _ => exact False.elim hp
  | neg _ ih =>
    obtain ⟨ψ, hψ, he⟩ := ih hp σ τ
    exact ⟨.neg ψ, hψ, fun v => not_congr (he v)⟩
  | conj _ _ ih jh =>
    obtain ⟨ψ, hψ, he⟩ := ih hp.1 σ τ
    obtain ⟨χ, hχ, hf⟩ := jh hp.2 σ τ
    exact ⟨.conj ψ χ, ⟨hψ, hχ⟩, fun v => and_congr (he v) (hf v)⟩
  | exNat _ ih =>
    obtain ⟨ψ, hψ, he⟩ := ih hp (shift σ) τ
    refine ⟨.exNat ψ, hψ, fun v => exists_congr fun k => ?_⟩
    simpa only [push_shift] using he (push k v.1, v.2)
  | exSet _ ih =>
    obtain ⟨ψ, hψ, he⟩ := ih hp σ (shift τ)
    refine ⟨.exSet ψ, hψ, fun v => exists_congr fun X => ?_⟩
    simpa only [push_shift] using he (v.1, push X v.2)

/-- An actual two-place definition with no other parameter slots. -/
def PlainOrder (R : Set ℕ → Set ℕ → Prop) : Prop :=
  ∃ φ : Formula 0 2, φ.Plain ∧
    ∀ X Y, R X Y ↔ φ.eval ∅ (Fin.elim0, push X (push Y Fin.elim0))

theorem PlainOrder.apply {R : Set ℕ → Set ℕ → Prop} (h : PlainOrder R) (i j : Fin r) :
    PlainRelation (fun v : Tuple n r => R (v.2 i) (v.2 j)) := by
  obtain ⟨φ, hp, he⟩ := h
  let τ := push i (push j Fin.elim0)
  obtain ⟨ψ, hψ, hf⟩ := Formula.rename_plain hp (Fin.elim0 : Fin 0 → Fin n) τ
  refine ⟨ψ, hψ, ?_⟩
  intro v
  have h0 : v.1 ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 := funext fun k => Fin.elim0 k
  have h2 : v.2 ∘ τ = push (v.2 i) (push (v.2 j) Fin.elim0) := by
    funext k
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  rw [← hf v]
  dsimp only
  rw [h0, h2]
  exact he _ _

def restNat (v : Tuple (n+1) r) : Tuple n r := (fun i => v.1 i.succ, v.2)
def restSet (v : Tuple n (r+1)) : Tuple n r := (v.1, fun i => v.2 i.succ)

namespace PlainRelation

variable {P Q : Tuple n r → Prop}

theorem congr (h : PlainRelation P) (e : ∀ v, Q v ↔ P v) : PlainRelation Q := by
  rw [show Q = P from funext fun v => propext (e v)]
  exact h

theorem neg (h : PlainRelation P) : PlainRelation fun v => ¬ P v := by
  obtain ⟨φ, hp, he⟩ := h
  exact ⟨.neg φ, hp, fun v => not_congr (he v)⟩

theorem conj (h : PlainRelation P) (g : PlainRelation Q) :
    PlainRelation fun v => P v ∧ Q v := by
  obtain ⟨φ, hp, he⟩ := h
  obtain ⟨ψ, hq, hg⟩ := g
  exact ⟨.conj φ ψ, ⟨hp, hq⟩, fun v => and_congr (he v) (hg v)⟩

theorem disj (h : PlainRelation P) (g : PlainRelation Q) :
    PlainRelation fun v => P v ∨ Q v :=
  (h.neg.conj g.neg).neg.congr fun _ => by tauto

theorem imp (h : PlainRelation P) (g : PlainRelation Q) :
    PlainRelation fun v => P v → Q v :=
  (h.neg.disj g).congr fun _ => imp_iff_not_or

theorem iff (h : PlainRelation P) (g : PlainRelation Q) :
    PlainRelation fun v => P v ↔ Q v :=
  ((h.imp g).conj (g.imp h)).congr fun _ => iff_iff_implies_and_implies

theorem exNat {A : Tuple n r → ℕ → Prop}
    (h : PlainRelation fun v : Tuple (n+1) r => A (restNat v) (v.1 0)) :
    PlainRelation fun v => ∃ i, A v i := by
  obtain ⟨φ, hp, he⟩ := h
  exact ⟨.exNat φ, hp, fun v => exists_congr fun i => he (push i v.1, v.2)⟩

theorem exSet {A : Tuple n r → Set ℕ → Prop}
    (h : PlainRelation fun v : Tuple n (r+1) => A (restSet v) (v.2 0)) :
    PlainRelation fun v => ∃ X, A v X := by
  obtain ⟨φ, hp, he⟩ := h
  exact ⟨.exSet φ, hp, fun v => exists_congr fun X => he (v.1, push X v.2)⟩

theorem allNat {A : Tuple n r → ℕ → Prop}
    (h : PlainRelation fun v : Tuple (n+1) r => A (restNat v) (v.1 0)) :
    PlainRelation fun v => ∀ i, A v i :=
  (exNat (A := fun v i => ¬ A v i) h.neg).neg.congr fun _ => by simp

theorem allSet {A : Tuple n r → Set ℕ → Prop}
    (h : PlainRelation fun v : Tuple n (r+1) => A (restSet v) (v.2 0)) :
    PlainRelation fun v => ∀ X, A v X :=
  (exSet (A := fun v X => ¬ A v X) h.neg).neg.congr fun _ => by simp

theorem same (i j : Fin r) : PlainRelation fun v : Tuple n r => v.2 i = v.2 j :=
  ⟨.atom (.same i j), trivial, fun _ => Iff.rfl⟩

end PlainRelation

/-- Variables and polynomial terms interpreted over number slots. -/
def Numeric (P : Tuple n r → ℕ) : Prop :=
  ∃ t : Term n, ∀ v, P v = t.eval v.1

namespace Numeric

variable {P Q : Tuple n r → ℕ}

theorem var (i : Fin n) : Numeric (fun v : Tuple n r => v.1 i) :=
  ⟨.var i, fun _ => rfl⟩

theorem zero : Numeric (fun _ : Tuple n r => 0) := ⟨.zero, fun _ => rfl⟩

theorem add (h : Numeric P) (g : Numeric Q) : Numeric (fun v => P v + Q v) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := g
  exact ⟨.add t u, fun v => congrArg₂ Nat.add (ht v) (hu v)⟩

theorem mul (h : Numeric P) (g : Numeric Q) : Numeric (fun v => P v * Q v) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := g
  exact ⟨.mul t u, fun v => congrArg₂ Nat.mul (ht v) (hu v)⟩

theorem lt (h : Numeric P) (g : Numeric Q) : PlainRelation fun v => P v < Q v := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := g
  exact ⟨.atom (.lt t u), trivial, fun v => by dsimp only; rw [ht, hu]; rfl⟩

theorem mem (h : Numeric P) (i : Fin r) : PlainRelation fun v => P v ∈ v.2 i := by
  obtain ⟨t, ht⟩ := h
  exact ⟨.atom (.mem t i), trivial, fun v => by dsimp only; rw [ht]; rfl⟩

end Numeric

end Idempotent_Ultrafilters.Mixed
