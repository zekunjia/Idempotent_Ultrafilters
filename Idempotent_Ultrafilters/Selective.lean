module

public import Idempotent_Ultrafilters.Basic
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Data.Finset.Powerset

/-! # Selectivity and well-founded trees of ultrafilter limits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter

abbrev Bits := ℕ → Bool
abbrev Witness := ℕ → ℕ

def supp (a : Bits) : Set ℕ := {n | a n = true}

/-- The two-colouring form of selectivity, on ordered pairs of distinct numbers. -/
def IsSelective (p : Ultrafilter ℕ) : Prop :=
  Free p ∧ ∀ c : ℕ → ℕ → Prop, ∃ H ∈ p, ∃ b : Prop,
    ∀ i ∈ H, ∀ j ∈ H, i < j → (c i j ↔ b)

/-- A leaf performs a continuous binary test. The inductive type allows
arbitrary well-founded nesting of countably branching nodes, with no
uniform finite height bound. -/
inductive Tree (I : Type) where
  | leaf (f : (I → Bool) → Bool) (hf : Continuous f)
  | node (t : ℕ → Tree I)

variable {I : Type}

def Tree.eval (p : Ultrafilter ℕ) : Tree I → (I → Bool) → Prop
  | .leaf f _, a => f a = true
  | .node t, a => {n | (t n).eval p a} ∈ p

def Tree.Mono : Tree I → Prop
  | .leaf f _ => Monotone f
  | .node t => ∀ n, (t n).Mono

def Represented (p v : Ultrafilter ℕ) : Prop :=
  ∃ t : Tree ℕ, t.Mono ∧ ∀ a, t.eval p a ↔ supp a ∈ v

variable {p : Ultrafilter ℕ}

theorem Tree.Mono.eval {t : Tree I} (ht : t.Mono) {x y : I → Bool}
    (hxy : x ≤ y) (hx : t.eval p x) : t.eval p y := by
  induction t with
  | leaf f hf =>
    change Monotone f at ht
    change f x = true at hx
    change f y = true
    exact top_unique (hx ▸ ht hxy : true ≤ f y)
  | node t ih =>
    exact mem_of_superset hx fun n hn => ih n (ht n) hn

/-- A simultaneous thinning for a sequence of large sets. -/
theorem IsSelective.diagonal (hp : IsSelective p) (P : ℕ → Set ℕ) (hP : ∀ i, P i ∈ p) :
    ∃ H ∈ p, ∀ i ∈ H, ∀ j ∈ H, i < j → j ∈ P i := by
  obtain ⟨H, hH, b, hb⟩ := hp.2 (fun i j => j ∈ P i)
  obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem hH
  obtain ⟨j, hj, hij, hjP⟩ :=
    Ultrafilter.nonempty_of_mem (inter_mem hH (inter_mem (hp.1.tail (i+1)) (hP i)))
  have h : b := (hb i hi j hj hij).mp hjP
  exact ⟨H, hH, fun k hk l hl hkl => (hb k hk l hl hkl).mpr h⟩

end Idempotent_Ultrafilters.Selective
