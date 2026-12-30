module

public import Idempotent_Ultrafilters.LawSublistingMain

/-! # Restriction of an extended law to all the old labels -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {w z : V → ℝ}

set_option synthInstance.maxSize 512

namespace Restrict

def up (j : B ⊆ D) (b : Member B) : Member D := ⟨b.val,j b.property⟩

def coord (j : B ⊆ D) : Coord B → Coord D
  | .inl n => .inl n
  | .inr (b,m) => .inr (up j b,m)

def sheet (j : B ⊆ D) (x : Sheet D) : Sheet B := x ∘ coord j

def boardMap (j : B ⊆ D) (x : Board N D) : Board N B := fun p => x (p.1,coord j p.2)

theorem continuous (j : B ⊆ D) : Continuous (boardMap (N := N) j) :=
  continuous_pi fun _ => continuous_apply _

theorem measurable (j : B ⊆ D) : Measurable (boardMap (N := N) j) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem sheet_measurable (j : B ⊆ D) : Measurable (sheet j) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem read_eq (j : B ⊆ D) (i : ℕ) (x : V) :
    boardMap j (board N H D i x) = board N H B i x := by
  funext p
  rcases p with ⟨_,a|⟨_,_|_⟩⟩ <;> rfl

variable {μ : ProbabilityMeasure (Board N B)} {ν : ProbabilityMeasure (Board N D)}

theorem law (j : B ⊆ D) (h : TransitiveZF N) (mh : H ∈ N) (mb : B ∈ N) (sub : B ⊆ H)
    (good : Good N H (family v) B w) (r : Reads N H B w μ) (s : Reads N H D z ν)
    (agree : ∀ E ∈ active N H B, z E = w E) :
    ν.map (boardMap j) = μ := by
  apply Law.Cube.ext
  intro A ha
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  refine tendsto_nhds_unique ?_ (r A ha)
  change Tendsto _ _ (𝓝 ((ν.val.map (boardMap j)) A).toReal)
  rw [Measure.map_apply (measurable j) (Law.Cube.measurable ha)]
  refine (s _ (ha.preimage (continuous j))).congr' (Eventually.of_forall fun i => ?_)
  simp only [mem_preimage,read_eq]
  exact agree _ ((active_alg h mh mb).clopen _ (board_active h mh mb sub good i) A ha)

theorem side_law (j : B ⊆ D) (a : Member (masks N)) (u : ν.map (boardMap j) = μ) :
    (ν.map (side a)).map (sheet j) = μ.map (side a) := by
  rw [← u,Law.Cube.map_map _ (sheet_measurable j) (side_measurable _),
    Law.Cube.map_map _ (side_measurable _) (measurable j)]
  rfl

end Restrict

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
