module

public import Idempotent_Ultrafilters.MassLedgerLimitBasic
public import Idempotent_Ultrafilters.MassLedgerAction

/-! # Exchangeability of each shifted pair of observations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words
open scoped Classical symmDiff

variable {N : Set V} {B : V}

theorem translate_involutive (h : TransitiveZF N) (a : Member (masks N)) :
    Function.Involutive (translate (B := B) h a) := by
  intro y
  funext i
  rcases i with n|⟨g,t⟩
  · simp [translate,Syntax.shifted]
  · have eq : (⟨(g.val ∆ a.val) ∆ a.val,
        mask_xor h (mask_xor h g.property a.property) a.property⟩ : Member (masks N)) = g :=
      Subtype.ext (by simp [symm_assoc])
    simp only [translate,eq]

theorem swap_translated (h : TransitiveZF N) (q : Syntax N B)
    (μ : ProbabilityMeasure (Signals N B)) (stationary : Stationary h μ)
    (c : Word ≃ ℕ) (s : ℕ → Member B) (g : V) :
    (translated h q μ c s g).map Prod.swap = translated h q μ c s g := by
  let a := pick h g
  let f := pairScan c.toEmbedding s (origin h) a ∘ q.board
  have m := pair_measurable c.toEmbedding s (origin h) a
  have swap : Prod.swap ∘ f = f ∘ translate h a := by
    funext y
    have e (z : Signals N B) : q.observe (origin h) (translate h a z) = q.observe a z :=
      congrFun (q.observe_translate h a) z
    change (scan c.toEmbedding s (q.observe a y),scan c.toEmbedding s (q.observe (origin h) y)) =
      (scan c.toEmbedding s (q.observe (origin h) (translate h a y)),
        scan c.toEmbedding s (q.observe a (translate h a y)))
    rw [e,← e (translate h a y),translate_involutive h a y]
  have mf : Measurable f := m.comp q.board_measurable
  unfold translated
  rw [Law.Cube.map_map μ m q.board_measurable,Law.Cube.map_map μ measurable_swap mf,swap,
    ← Law.Cube.map_map μ mf (translate_measurable h a),stationary]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
