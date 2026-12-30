module

public import Idempotent_Ultrafilters.MassLedgerDigitsBase
public import Idempotent_Ultrafilters.MassLedgerLimitBasic

/-! # Coding translated limits from the same ground cylinder prices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law Law.Orbit Filter
open Idempotent_Ultrafilters.Universe.Dyadic
open scoped Classical Topology

variable {N W : Set V} {B : V} {μ : ProbabilityMeasure (Signals N B)}

set_option synthInstance.maxSize 512

namespace Digits

variable (h : TransitiveZF N) (q : Syntax N B) (c : Word ≃ ℕ) (s : ℕ → Member B) (a : Mask)

theorem triple_continuous (g : Member (masks N)) :
    Continuous (tripleRead a ∘ pairScan c.toEmbedding s (origin h) g ∘ q.board) := by
  have t := sample_continuous h q c s
  change Continuous (fun y => ((sample c.toEmbedding s (q.observe (origin h) y)).1,
    (sample c.toEmbedding s (q.observe (origin h) y)).2,
    if a = ∅ then (sample c.toEmbedding s (q.observe (origin h) y)).2
    else (sample c.toEmbedding s (q.observe g y)).2))
  refine t.fst.prodMk (t.snd.prodMk ?_)
  by_cases e : a = ∅
  · simp only [ite_eq_left e]
    exact t.snd
  · simp only [ite_eq_right e]
    change Continuous (fun y : Signals N B => fun i => y (.inr (g,s i)))
    exact continuous_pi fun _ => continuous_apply _

theorem triple_eq (g : Member (masks N)) (x : V) :
    let b := q.board (signals N B x)
    let z := tripleRead a (pairScan c.toEmbedding s (origin h) g b)
    Dyadic.bits (tripleDigits c z) =
      System.tripleSegment (fun i => (s i).val) (if a = ∅ then ∅ else g.val) x := by
  intro b z
  ext j
  have parity : (∃ i, j = i+i) ∨ ∃ i, j = i+i+1 := by
    by_cases e : j % 2 = 0
    · exact Or.inl ⟨j/2, by omega⟩
    · exact Or.inr ⟨j/2, by omega⟩
  change tripleDigits c z j = true ↔ _
  unfold System.tripleSegment
  rcases parity with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [tripleDigits_even,SeedCode.zip_even]
    change i ∈ sampleCode (weave c)
      (sample c.toEmbedding s (q.observe (origin h) (signals N B x))) ↔ _
    rw [sample_eq]
  · rw [tripleDigits_odd,SeedCode.zip_odd]
    by_cases e : a = ∅ <;>
      simp only [z,b,tripleRead,Law.Orbit.assemble,forget,pairScan,scan,sample,side,Syntax.board,
        Syntax.observe,Function.comp_apply,origin,e,ite_true,ite_false,signals,mem_ofPred_eq,
        decide_eq_true_eq]

theorem triple_weight {w : V → ℝ}
    (price : ∀ A : Set (Signals N B), IsClopen A →
      μ.toMeasure.real A = w (ZFSet.sep (fun x => signals N B x ∈ A) (world N B)))
    {g : V} (hg : g ∈ masks N) (k : ℕ) :
    weight (System.binary c a (translated h q μ c s g)) k =
      w (sectionOf N B (System.tripleSegment (fun i => (s i).val)
        (if a = ∅ then ∅ else g)) k) := by
  have p := pair_measurable c.toEmbedding s (origin h) (pick h g)
  have ct := tripleRead_continuous a
  have cd := tripleDigits_continuous c
  have m := ct.measurable.comp (p.comp q.board_measurable)
  unfold System.binary translated
  rw [Cube.map_map _ p q.board_measurable,
    Cube.map_map _ ct.measurable (p.comp q.board_measurable),
    Cube.map_map _ cd.measurable m]
  apply weight_eq price _ (cd.comp (triple_continuous h q c s a (pick h g))) (cd.measurable.comp m)
  intro x
  have eq := triple_eq h q c s a (pick h g) x
  have ep : (pick h g).val = g := by simp [pick,hg]
  dsimp only at eq
  rw [ep] at eq
  exact eq

theorem triple_term (hw : TransitiveZF W) (mx : world N B ∈ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W)
    {n} {k : Env n → ℕ} {g : Env n → V} (hk : Number W k) (mg : Term W g) :
    Term W (fun u => sectionOf N B (System.tripleSegment (fun i => (s i).val) (g u)) (k u)) := by
  apply section_term hw mx hk
  have j := (Universe.first W (n+1)).num hw
  have x := Universe.first W n
  exact SeedCode.zip_term hw (System.segment_term hw ms x)
    (realAbstraction hw (fun v j => ZFSet.pair (g (drop v)) (s j).val ∈ v 0)
      ((mg.weaken.weaken.pair (Diagonal.term hw ms j) hw).mem x.weaken))

theorem weight_tendsto {p : Ultrafilter V} {π : Joint Decorated Decorated}
    {f : V → Joint Decorated Decorated} (t : Tendsto f p.toFilter (𝓝 π)) (k : ℕ) :
    Tendsto (fun g => weight (System.binary c a (f g)) k) p.toFilter
      (𝓝 (weight (System.binary c a π) k)) := by
  have t₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t
    (tripleRead_continuous a)
  have t₂ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t₁
    (tripleDigits_continuous c)
  have e : (System.binary c a π).toMeasure (frontier {x | word k x}) = 0 := by
    rw [isClopen_iff_frontier_eq_empty.mp (word_clopen k),measure_empty]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' t₂ e)

end Digits

/-- The rational cuts of each translated word are internal in W, so
their traced limit is also internal. The full law need not lie in W. -/
theorem Ground.triple_code (ground : Ground N B μ) (h : TransitiveZF N) (mb : B ∈ N)
    (q : Syntax N B) (c : Word ≃ ℕ) (s : ℕ → Member B) (a : Mask)
    (hw : TransitiveZF W) (inc : N ⊆ W) (ms : omegaGraph (fun i => (s i).val) ∈ W)
    {p : Ultrafilter V} {π : Joint Decorated Decorated}
    (tr : Trace W p.toFilter) (ev : ∀ᶠ g in p, g ∈ masks N)
    (t : Tendsto (translated h q μ c s) p.toFilter (𝓝 π)) :
    code (System.binary c a π) ∈ reals W := by
  obtain ⟨w,mw,price⟩ := ground.lift_price hw inc
  apply code_of_comparisons hw
  intro n k i j hk hi hj
  let f := fun v : Env n => fun g : V =>
    w (Digits.sectionOf N B (System.tripleSegment (fun i => (s i).val)
      (if a = ∅ then ∅ else g)) (k v))
  have cut : Cut W (fun v : Env (n+1) => f (drop v) (v 0)) := by
    apply mw
    apply Digits.triple_term s hw (inc (world_mem h mb)) ms hk.lift
    by_cases e : a = ∅
    · simp only [e,ite_true]
      exact Term.param hw.empty
    · simp only [ite_eq_right e]
      exact Universe.first W n
  have lim : Cut W (fun v => weight (System.binary c a π) (k v)) := by
    apply cut.limit tr hw
    intro v _
    refine (Digits.weight_tendsto c a t (k v)).congr' ?_
    filter_upwards [ev] with g hg
    exact Digits.triple_weight h q c s a price hg (k v)
  exact lim.lower id hi hj

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
