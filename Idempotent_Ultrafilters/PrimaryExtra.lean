module

public import Idempotent_Ultrafilters.Unqueried

/-!
# Numerical input streams and reindexing

The input of a numerical term may be any function on the natural numbers,
not just a bit stream. In this generality the finite read bound is local.
For subsets of a countable index set, a bijection to the natural numbers
lets us apply the same formula syntax, including its fixed parameter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters

namespace Primary.Term

def baire : Term → (ℕ → ℕ) → (ℕ → ℕ) → List ℕ → ℕ
  | zero, _, _, _ => 0
  | succ t, X, B, v => t.baire X B v + 1
  | arg i, _, _, v => v.getD i 0
  | input t, X, B, v => X (t.baire X B v)
  | param t, X, B, v => B (t.baire X B v)
  | pair s t, X, B, v => Nat.pair (s.baire X B v) (t.baire X B v)
  | iter a b t, X, B, v =>
    Nat.rec (motive := fun _ => ℕ) (a.baire X B v)
      (fun i y => b.baire X B (i :: y :: v)) (t.baire X B v)

theorem baire_digit (t : Term) (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    t.baire (digit ∘ x) B v = t.eval x B v := by
  induction t generalizing v <;> simp only [baire, eval, Function.comp_apply, *]

/-- Simultaneous continuity allows either stream to vary. -/
theorem continuous_baire (t : Term) (v : List ℕ) :
    Continuous fun u : (ℕ → ℕ) × (ℕ → ℕ) => t.baire u.1 u.2 v := by
  induction t generalizing v with
  | zero | arg => exact continuous_const
  | succ t ih => exact (continuous_of_discreteTopology (f := Nat.succ)).comp (ih v)
  | input t ih =>
    exact continuous_index (f := fun u i => u.1 i) (ih v)
      fun i => (continuous_apply i).comp continuous_fst
  | param t ih =>
    exact continuous_index (f := fun u i => u.2 i) (ih v)
      fun i => (continuous_apply i).comp continuous_snd
  | pair s t hs ht =>
    exact (continuous_of_discreteTopology (f := fun p : ℕ × ℕ => Nat.pair p.1 p.2)).comp
      ((hs v).prodMk (ht v))
  | iter a b t ha hb ht =>
    let step (u : (ℕ → ℕ) × (ℕ → ℕ)) :=
      Nat.rec (motive := fun _ => ℕ) (a.baire u.1 u.2 v)
        (fun i y => b.baire u.1 u.2 (i :: y :: v))
    refine continuous_index (f := step) (ht v) ?_
    intro n
    induction n with
    | zero => exact ha v
    | succ n ih =>
      exact continuous_index (f := fun u y => b.baire u.1 u.2 (n :: y :: v)) ih
        (fun y => hb (n :: y :: v))

theorem continuous_baire_query (t : Term) (B : ℕ → ℕ) (v : List ℕ) :
    Continuous fun X m => t.baire X B (m :: v) :=
  continuous_pi fun m =>
    (t.continuous_baire (m :: v)).comp (continuous_id.prodMk continuous_const)

theorem baire_bound (t : Term) (X B : ℕ → ℕ) (v : List ℕ) :
    ∃ k : ℕ, ∀ Y : ℕ → ℕ, (∀ i < k, Y i = X i) → t.baire Y B v = t.baire X B v := by
  let f (Y : ℕ → ℕ) := t.baire Y B v
  have hf : Continuous f :=
    (t.continuous_baire v).comp (continuous_id.prodMk continuous_const)
  obtain ⟨_, ⟨z,k,rfl⟩, hx, sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show X ∈ f ⁻¹' {f X} from rfl) ((isOpen_discrete _).preimage hf)
  rw [← PiNat.mem_cylinder_iff_eq.mp hx] at sub
  exact ⟨k,fun _ e => sub (PiNat.mem_cylinder_iff.mpr e)⟩

end Primary.Term

theorem Primary.reindex_iff {I : Type} (e : I ≃ ℕ) {U : Ultrafilter ℕ} {D : Set I → Prop} :
    ArithReducible U D ↔ Primary.Definable U (fun A => D (e ⁻¹' A)) := by
  rw [← Primary.arith_iff_primary]
  refine ⟨fun h => h.reindex e, fun h => ?_⟩
  simpa only [← Set.preimage_comp, Equiv.symm_comp_self, Set.preimage_id] using h.reindex e.symm

theorem Primary.paired_iff {U : Ultrafilter ℕ} {D : Set (ℕ × ℕ) → Prop} :
    ArithReducible U D ↔ Primary.Definable U (fun A => D ((fun t => Nat.pair t.1 t.2) ⁻¹' A)) :=
  Primary.reindex_iff ⟨_, Nat.unpair, fun t => Nat.unpair_pair t.1 t.2, Nat.pair_unpair⟩

end Idempotent_Ultrafilters
