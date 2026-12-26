module

public import Idempotent_Ultrafilters.UniverseReadAt
public import Idempotent_Ultrafilters.UniverseReflectGraph

/-! # Finite restrictions of arbitrary labelled tracks -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N : Set V}

namespace Track

variable {U : V} {s : ℕ → V}

noncomputable def initial (s : ℕ → V) (n : ℕ) : V :=
  ZFSet.range fun i : Fin n => ZFSet.pair (nat i.val) (s i.val)

theorem initial_subset (s : ℕ → V) (n : ℕ) : initial s n ⊆ omegaGraph s := by
  intro x hx
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
  exact mem_omegaGraph.mpr ⟨i.val,rfl⟩

theorem initial_read (s : ℕ → V) {i n : ℕ} (hi : i < n) :
    readAt (initial s n) i = s i := by
  have sub := initial_subset s n
  have fn : Functional (initial s n) := fun _ _ _ a b => Diagonal.functional s (sub a) (sub b)
  rw [readAt,checkedGraph,ite_eq_left fn]
  exact fn.apply_eq (ZFSet.mem_range.mpr ⟨⟨i,hi⟩,rfl⟩)

/-- A common set bounding all finite approximations, including those of
sequences external to the model. -/
theorem initial_bound (h : TransitiveZF M) (hu : U ∈ M) :
    ∃ B ∈ M, ∀ s : ℕ → V, (∀ i, s i ∈ U) → ∀ n, initial s n ∈ B := by
  obtain ⟨C,hc,cc⟩ := Fusion.bound h h.infinity hu
  obtain ⟨B,hb,eb⟩ := h.power _ hc
  refine ⟨B,hb,?_⟩
  intro s hs n
  have sub : initial s n ⊆ C := by
    intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact cc _ (nat_mem_omega i.val) _ (hs i.val)
  have fin : FiniteV (initial s n) := by
    apply (finite_range fun i : Fin n => ZFSet.pair (nat i.val) (s i.val)).subset
    exact fun _ hz => ZFSet.mem_range.mp hz
  exact (eb _).mpr ⟨finiteV_mem h fin (fun _ hz => h.transitive hc (sub hz)),sub⟩

abbrev Rule := ℕ → Set ℕ → (ℕ → V) → Prop

def Local (Q : Rule) : Prop :=
  ∀ n X Y s t, (∀ i < n, i ∈ X ↔ i ∈ Y) → (∀ i < n, s i = t i) →
    (Q n X s ↔ Q n Y t)

def Internal (M : Set V) (Q : Rule) : Prop :=
  ∀ {k} {n : Env k → ℕ} {X : Env k → Set ℕ} {r : Env k → V},
    Number M n → RealTerm M X → Term M r →
      Definable M fun v => Q (n v) (X v) (readAt (r v))

end Track

end Idempotent_Ultrafilters.Universe
