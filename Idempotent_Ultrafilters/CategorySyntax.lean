module

public import Idempotent_Ultrafilters.CategoryHierarchy

/-!
# First-order arithmetic with a real parameter

The only varying set predicate is membership in the input. The numerical
parameter function can store finitely many functions on separate columns.
Number variables use de Bruijn indices. In particular, quantification neither
changes the parameter nor adds symbols to the language.

At each fixed height, one finite formula reads all the corresponding
countable cylinder constructions. The parameter records a label at each
node and finite initial segments at leaves. The formula depends on the
height; this is not a uniform satisfaction predicate for arbitrary syntax.
-/

@[expose] public section

open Set

namespace Idempotent_Ultrafilters.Cantor

inductive Term where
  | var (i : ℕ)
  | num (n : ℕ)
  | add (t u : Term)
  | mul (t u : Term)
  | pair (t u : Term)
  | param (t : Term)

def Term.eval (B ρ : ℕ → ℕ) : Term → ℕ
  | .var i => ρ i
  | .num n => n
  | .add t u => t.eval B ρ + u.eval B ρ
  | .mul t u => t.eval B ρ * u.eval B ρ
  | .pair t u => Nat.pair (t.eval B ρ) (u.eval B ρ)
  | .param t => B (t.eval B ρ)

inductive Formula where
  | eq (t u : Term)
  | lt (t u : Term)
  | input (t : Term)
  | neg (φ : Formula)
  | conj (φ ψ : Formula)
  | ex (φ : Formula)

def push (i : ℕ) (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => i
  | n+1 => ρ n

def Formula.eval (B ρ : ℕ → ℕ) (x : Set ℕ) : Formula → Prop
  | .eq t u => t.eval B ρ = u.eval B ρ
  | .lt t u => t.eval B ρ < u.eval B ρ
  | .input t => t.eval B ρ ∈ x
  | .neg φ => ¬ φ.eval B ρ x
  | .conj φ ψ => φ.eval B ρ x ∧ ψ.eval B ρ x
  | .ex φ => ∃ i, φ.eval B (push i ρ) x

def Formula.depth : Formula → ℕ
  | .eq .. | .lt .. | .input .. => 0
  | .neg φ => φ.depth
  | .conj φ ψ => max φ.depth ψ.depth + 1
  | .ex φ => φ.depth + 1

theorem Layer.neg {r : ℕ} {D : Family} (h : Layer FiniteTest r D) :
    Layer FiniteTest r Dᶜ := by
  induction h with
  | base h =>
    obtain ⟨k, hk⟩ := h
    exact .base ⟨k, fun x y hxy => not_congr (hk x y hxy)⟩
  | @sup _ D _ ih =>
    have eq : {x | ∃ i, x ∈ D i}ᶜ = {x | ∀ i, x ∈ (D i)ᶜ} := by ext; simp
    rw [eq]
    exact .inf (D := fun i => (D i)ᶜ) ih
  | @inf _ D _ ih =>
    have eq : {x | ∀ i, x ∈ D i}ᶜ = {x | ∃ i, x ∈ (D i)ᶜ} := by ext; simp
    rw [eq]
    exact .sup (D := fun i => (D i)ᶜ) ih

theorem Formula.bounded (φ : Formula) (B ρ : ℕ → ℕ) :
    Layer FiniteTest φ.depth {x | φ.eval B ρ x} := by
  induction φ generalizing ρ with
  | eq t u => exact .base ⟨0, fun _ _ _ => Iff.rfl⟩
  | lt t u => exact .base ⟨0, fun _ _ _ => Iff.rfl⟩
  | input t =>
    exact .base ⟨t.eval B ρ + 1, fun _ _ h => h _ (Nat.lt_succ_self _)⟩
  | neg φ ih => exact (ih ρ).neg
  | ex φ ih =>
    exact .sup (D := fun i => {x | φ.eval B (push i ρ) x}) (fun i => ih _)
  | conj φ ψ ih jh =>
    let D (i : ℕ) : Family := if i = 0 then {x | φ.eval B ρ x} else {x | ψ.eval B ρ x}
    have h : ∀ i, Layer FiniteTest (max φ.depth ψ.depth) (D i) := by
      intro i
      dsimp [D]
      split
      · exact (ih ρ).pad (le_max_left _ _)
      · exact (jh ρ).pad (le_max_right _ _)
    have e : {x | (φ.conj ψ).eval B ρ x} = {x | ∀ i, x ∈ D i} := by
      ext x
      constructor
      · rintro ⟨hx, hy⟩ i
        dsimp [D]
        split <;> assumption
      · exact fun h => ⟨h 0, h 1⟩
    rw [e]
    exact .inf h

/-- A family given by a single arithmetic formula with fixed number and
function parameters. Only finitely many entries of the assignment are used. -/
def Definable (D : Family) : Prop :=
  ∃ (φ : Formula) (B ρ : ℕ → ℕ), D = {x | φ.eval B ρ x}

theorem Definable.arithmetic {D : Family} (h : Definable D) : Arithmetic D := by
  obtain ⟨φ, B, ρ, rfl⟩ := h
  exact ⟨φ.depth, φ.bounded B ρ⟩

theorem not_definable {U : Ultrafilter ℕ} (h : Free U) : ¬ Definable (large U) :=
  fun he => not_arithmetic h he.arithmetic

namespace Formula

def all (p : Formula) := p.neg.ex.neg
def either (p q : Formula) := (p.neg.conj q.neg).neg
def implies (p q : Formula) := (p.conj q.neg).neg
def iff' (p q : Formula) := (p.implies q).conj (q.implies p)

@[simp] theorem eval_all (p : Formula) (B ρ : ℕ → ℕ) (x : Set ℕ) :
    p.all.eval B ρ x ↔ ∀ i, p.eval B (push i ρ) x := by
  simp [all, eval]

@[simp] theorem eval_either (p q : Formula) (B ρ : ℕ → ℕ) (x : Set ℕ) :
    (p.either q).eval B ρ x ↔ p.eval B ρ x ∨ q.eval B ρ x := by
  simp only [either, eval]
  tauto

@[simp] theorem eval_implies (p q : Formula) (B ρ : ℕ → ℕ) (x : Set ℕ) :
    (p.implies q).eval B ρ x ↔ (p.eval B ρ x → q.eval B ρ x) := by
  simp [implies, eval]

@[simp] theorem eval_iff' (p q : Formula) (B ρ : ℕ → ℕ) (x : Set ℕ) :
    (p.iff' q).eval B ρ x ↔ (p.eval B ρ x ↔ q.eval B ρ x) := by
  simp only [iff', eval, eval_implies, iff_iff_implies_and_implies]

end Formula

namespace TreeCode

/-- Column 0 is for local data; column i+1 contains the i-th subtree. -/
def split (B : ℕ → ℕ) (i : ℕ) (j : ℕ) := B (Nat.pair (i+1) j)

def join (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  match n.unpair.1 with
  | 0 => a n.unpair.2
  | i+1 => f i n.unpair.2

@[simp] theorem join_root (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (i : ℕ) :
    join a f (Nat.pair 0 i) = a i := by simp [join]

@[simp] theorem split_join (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (i : ℕ) :
    split (join a f) i = f i := by funext j; simp [split, join]

/-- Read slot t at the node reached by the k most recent branch variables.
The offset skips any auxiliary variables introduced at a leaf. -/
def address : ℕ → ℕ → Term → Term
  | 0, _, t => t
  | k+1, s, t => address k (s+1) (.pair (.add (.var s) (.num 1)) t)

def descend : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, B, _ => B
  | k+1, B, ρ => split (descend k B (fun j => ρ (j+1))) (ρ 0)

theorem address_eval (k s : ℕ) (t : Term) (B ρ : ℕ → ℕ) :
    B ((address k s t).eval B ρ) = descend k B (fun j => ρ (s+j)) (t.eval B ρ) := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih =>
    rw [address, ih, descend]
    simp [Term.eval, split, Nat.add_comm, Nat.add_left_comm]

def cell (k s : ℕ) (t : Term) : Term := .param (address k s (.pair (.num 0) t))

def test : ℕ → ℕ → Formula
  | 0, k =>
      .all (.implies (.lt (.var 0) (cell k 1 (.num 0)))
        (.iff' (.input (.var 0)) (.eq (cell k 1 (.add (.var 0) (.num 1))) (.num 0))))
  | n+1, k =>
      let tag := Formula.eq (cell k 0 (.num 0)) (.num 0)
      .either (.conj tag (.ex (test n (k+1)))) (.conj tag.neg (.all (test n (k+1))))

def read : ℕ → (ℕ → ℕ) → Family
  | 0, B => cylinder {i | B (Nat.pair 0 (i+1)) = 0} (B (Nat.pair 0 0))
  | n+1, B =>
      if B (Nat.pair 0 0) = 0 then {x | ∃ i, x ∈ read n (split B i)}
      else {x | ∀ i, x ∈ read n (split B i)}

theorem test_eval (n k : ℕ) (B ρ : ℕ → ℕ) (x : Set ℕ) :
    (test n k).eval B ρ x ↔ x ∈ read n (descend k B ρ) := by
  induction n generalizing ρ k with
  | zero =>
    simp only [test, Formula.eval_all, Formula.eval_implies, Formula.eval_iff',
      Formula.eval, cell, Term.eval, address_eval, read, cylinder, mem_ofPred_eq]
    simp [push, Nat.add_comm]
  | succ n ih =>
    simp only [test, Formula.eval_either, Formula.eval, Formula.eval_all,
      cell, Term.eval, address_eval, ih, read]
    simp only [Nat.zero_add, descend, push]
    split <;> simp_all

theorem read_layer (r : ℕ) (B : ℕ → ℕ) : Layer Cylinder r (read r B) := by
  induction r generalizing B with
  | zero => exact .base ⟨_, _, rfl⟩
  | succ n ih =>
    rw [read]
    split
    · exact .sup (D := fun i => read n (split B i)) (fun i => ih _)
    · exact .inf (D := fun i => read n (split B i)) (fun i => ih _)

theorem exists_read {r : ℕ} {D : Family} (h : Layer Cylinder r D) :
    ∃ B, D = read r B := by
  classical
  induction h with
  | base h =>
    obtain ⟨s, k, rfl⟩ := h
    let a : ℕ → ℕ := fun i => if i = 0 then k else if i-1 ∈ s then 0 else 1
    refine ⟨join a (fun _ _ => 0), ?_⟩
    simp [read, a]
  | @sup r D _ ih =>
    choose f hf using ih
    refine ⟨join (fun _ => 0) f, ?_⟩
    simp [read, hf]
  | @inf r D _ ih =>
    choose f hf using ih
    refine ⟨join (fun _ => 1) f, ?_⟩
    simp [read, hf]

end TreeCode

theorem fixed_evaluator (r : ℕ) :
    ∃ φ : Formula, ∀ D : Family,
      Layer Cylinder r D ↔ ∃ B, D = {x | φ.eval B (fun _ => 0) x} := by
  refine ⟨TreeCode.test r 0, fun D => ?_⟩
  have e (B : ℕ → ℕ) :
      {x | (TreeCode.test r 0).eval B (fun _ => 0) x} = TreeCode.read r B := by
    ext x
    exact TreeCode.test_eval r 0 B (fun _ => 0) x
  simp only [e]
  exact ⟨TreeCode.exists_read, fun ⟨B, h⟩ => h.symm ▸ TreeCode.read_layer r B⟩

theorem definable_iff_arithmetic {D : Family} : Definable D ↔ Arithmetic D := by
  refine ⟨Definable.arithmetic, fun h => ?_⟩
  obtain ⟨r, hr⟩ := arithmetic_iff_cylinders.mp h
  obtain ⟨φ, hφ⟩ := fixed_evaluator r
  obtain ⟨B, e⟩ := (hφ D).mp hr
  exact ⟨φ, B, fun _ => 0, e⟩

end Idempotent_Ultrafilters.Cantor
