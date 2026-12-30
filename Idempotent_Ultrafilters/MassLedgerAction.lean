module

public import Idempotent_Ultrafilters.MassLedgerData
public import Idempotent_Ultrafilters.MassLedgerSearch

/-! # Translation and recurrence of the observable signal law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter
open scoped Classical symmDiff

variable {N : Set V} {B : V} {v : Mixed.Family}

/-- Shift the seed bits and relabel the entire array of answers together. -/
noncomputable def translate (h : TransitiveZF N) (g : Member (masks N))
    (y : Signals N B) : Signals N B
  | .inl n => Syntax.shifted g y n
  | .inr (a,t) => y (.inr (⟨a.val ∆ g.val,mask_xor h a.property g.property⟩,t))

theorem translate_measurable (h : TransitiveZF N) (g : Member (masks N)) :
    Measurable (translate (B := B) h g) := by
  apply Measurable.of_eval
  rintro (n|⟨a,t⟩)
  · exact Syntax.shifted_measurable g n
  · exact measurable_pi_apply _

def Stationary (h : TransitiveZF N) (μ : ProbabilityMeasure (Signals N B)) :=
  ∀ g : Member (masks N), μ.map (translate h g) = μ

namespace Syntax

def Recurs (q : Syntax N B) (μ : ProbabilityMeasure (Signals N B)) (v : Mixed.Family) :=
  ∀ U ∈ v, ∀ F : Finset (Member (masks N) × Member B),
    ∀ᵐ y ∂μ.toMeasure, {m ∈ U | ∀ p ∈ F, q.test p.1 p.2 m y = y (.inr p)}.Infinite

variable (q : Syntax N B) (h : TransitiveZF N)

theorem shifted_origin (y : Signals N B) (n : ℕ) : shifted (origin h) y n = y (.inl n) := by
  simp [shifted,origin]

theorem observe_translate (g : Member (masks N)) :
    q.observe (origin h) ∘ translate h g = q.observe g := by
  have zero : (⟨∅ ∆ g.val,mask_xor h (empty_mask h) g.property⟩ : Member (masks N)) = g :=
    Subtype.ext ((symm_comm _ _).trans (symm_empty _))
  have ans (y : Signals N B) (t : Member B) :
      translate h g y (.inr (origin h,t)) = y (.inr (g,t)) := by
    simp only [origin,translate,zero]
  have look (y : Signals N B) (a : V) :
      lookup (origin h) (translate h g y) a = lookup g y a := by
    by_cases ha : a ∈ B <;> simp only [lookup,ha,dite_true,dite_false,ans]
  have args (y : Signals N B) (t : Member B) :
      q.arguments (origin h) t (translate h g y) = q.arguments g t y := by
    simp only [arguments,shifted_origin,translate,look]
  funext y j
  rcases j with n|⟨t,_|m⟩
  · exact shifted_origin h (translate h g y) n
  · exact ans y t
  · simp only [Function.comp_apply,observe,test,args]

variable (μ : ProbabilityMeasure (Signals N B))

theorem same (s : Stationary h μ) (g : Member (masks N)) :
    (μ.map q.board).map (side g) = (μ.map q.board).map (side (origin h)) := by
  rw [Law.Cube.map_map μ (side_measurable _) q.board_measurable,
    Law.Cube.map_map μ (side_measurable _) q.board_measurable]
  change μ.map (q.observe g) = μ.map (q.observe (origin h))
  rw [← q.observe_translate h g,← Law.Cube.map_map μ (q.observe_measurable _)
    (translate_measurable h g),s g]

theorem shifts {J : Set ℕ} (hj : J ∈ reals N) :
    ∀ᵐ b ∂(μ.map q.board).val, ∀ i : ℕ, side (shift hj) b (.inl i) =
      (side (origin h) b (.inl i) ^^ Decidable.decide (i ∈ J)) := by
  apply ae_all_iff.mpr
  intro i
  have meas : MeasurableSet {b : Board N B | side (shift hj) b (.inl i) =
      (side (origin h) b (.inl i) ^^ Decidable.decide (i ∈ J))} :=
    measurableSet_eq_fun (measurable_pi_apply _)
      ((measurable_of_countable (fun x : Bool => x ^^ Decidable.decide (i ∈ J))).comp
        (measurable_pi_apply _))
  apply (ae_map_iff q.board_measurable.aemeasurable meas).mpr
  refine Eventually.of_forall fun y => ?_
  change shifted (shift hj) y i = (shifted (origin h) y i ^^ Decidable.decide (i ∈ J))
  rw [shifted_origin]
  simp [shifted,shift,mem_real]

theorem recurrent (a : q.Recurs μ v) : Recurrent (μ.map q.board) v := by
  intro U hu F
  have later (k : ℕ) : ∀ᵐ b ∂(μ.map q.board).toMeasure, b ∈ ⋃ n, boardWindow F U k n := by
    apply (ae_map_iff q.board_measurable.aemeasurable (MeasurableSet.iUnion fun n =>
      Law.Cube.measurable (boardWindow_clopen F U k n))).mpr
    filter_upwards [a U hu F] with y hy
    obtain ⟨m,hm,gt⟩ := hy.exists_gt k
    exact mem_iUnion.mpr ⟨m,m,le_rfl,gt.le,hm⟩
  filter_upwards [ae_all_iff.mpr later] with b hb
  apply Set.infinite_iff_exists_gt.mpr
  intro k
  obtain ⟨_,m,_,km,hm⟩ := mem_iUnion.mp (hb (k+1))
  exact ⟨m,hm,km⟩

end Syntax

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
