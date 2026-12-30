module

public import Idempotent_Ultrafilters.MassLedgerInput
public import Idempotent_Ultrafilters.MassTripleCode

/-! # Coding the sampled marginal from ordinary cylinder prices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law Law.Orbit Filter
open Idempotent_Ultrafilters.Universe.Dyadic
open scoped Classical Topology

variable {N W : Set V} {B : V} {μ : ProbabilityMeasure (Signals N B)}

set_option synthInstance.maxSize 512

namespace Ground

/-- A single code for prices works unchanged in the larger model, even
when the external sequence of labels does not belong to the small one. -/
theorem lift_price (g : Ground N B μ) (hw : TransitiveZF W) (inc : N ⊆ W) :
    ∃ w, Internal W w ∧ ∀ A : Set (Signals N B), IsClopen A →
      μ.toMeasure.real A = w (ZFSet.sep (fun x => signals N B x ∈ A) (world N B)) := by
  obtain ⟨L,ml,code⟩ := g
  refine ⟨readWeight L,readWeight_internal hw (inc ml),fun A ha => ?_⟩
  exact (readWeight_eq ⟨measureReal_nonneg,
    (measureReal_mono (subset_univ A)).trans_eq probReal_univ⟩ (code A ha)).symm

end Ground

namespace Digits

/-- Cylinder of a given word, read on a (possibly interleaved) stream. -/
def sectionOf (N : Set V) (B : V) (R : V → Set ℕ) (k : ℕ) : V :=
  ZFSet.sep (fun x => ∀ i < Track.size k, i ∈ R x ↔ Track.entry k i = 1) (world N B)

theorem section_term (hw : TransitiveZF W) (mx : world N B ∈ W)
    {n : ℕ} {k : Env n → ℕ} {R : Env n → V → Set ℕ}
    (hk : Number W k)
    (t : RealTerm W (fun u : Env (n+1) => R (drop u) (u 0))) :
    Term W (fun u => sectionOf N B (R u) (k u)) := by
  apply (Term.param mx).comprehend hw
  apply allNat hw
  have i := (Universe.first W (n+1)).num hw
  exact ((i.mem (Track.size_def hw hk.lift.lift)).congr fun _ _ => nat_mem).imp
    ((FilterTest.digit i t.weaken).iff
      (((Track.entry_def hw hk.lift.lift i).eq (Term.param (nat_mem_model hw 1))).congr
        fun _ _ => nat_inj.eq_iff))

theorem weight_eq {w : V → ℝ}
    (price : ∀ A : Set (Signals N B), IsClopen A →
      μ.toMeasure.real A = w (ZFSet.sep (fun x => signals N B x ∈ A) (world N B)))
    (f : Signals N B → ℕ → Bool) (cf : Continuous f) (mf : Measurable f)
    {R : V → Set ℕ} (eq : ∀ x, Dyadic.bits (f (signals N B x)) = R x) (k : ℕ) :
    weight (μ.map f) k = w (sectionOf N B R k) := by
  rw [weight,measureReal_def,
    ProbabilityMeasure.map_apply' _ mf.aemeasurable (Cube.measurable (word_clopen k))]
  refine (price _ ((word_clopen k).preimage cf)).trans (congrArg w ?_)
  ext x
  rw [sectionOf,ZFSet.mem_sep,ZFSet.mem_sep,← eq]
  rfl

variable (h : TransitiveZF N) (q : Syntax N B) (c : Word ≃ ℕ) (s : ℕ → Member B)

theorem sample_continuous :
    Continuous (sample c.toEmbedding s ∘ q.observe (origin h)) := by
  have e : sample c.toEmbedding s ∘ q.observe (origin h) =
      fun y => ((fun i => y (.inl (c i))),fun j => y (.inr (origin h,s j))) := by
    funext y
    refine Prod.ext (funext fun i => ?_) rfl
    simp [sample,Syntax.observe,Syntax.shifted,origin]
  rw [e]
  exact (continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)

theorem sample_eq (x : V) :
    sampleCode (weave c) (sample c.toEmbedding s (q.observe (origin h) (signals N B x))) =
      System.segment (fun i => (s i).val) x := by
  rw [sampleCode_weave]
  simp [System.segment,sample,Syntax.observe,Syntax.shifted,origin,signals]
  apply congrArg (SeedCode.zip _)
  ext i
  exact ⟨fun a => of_decide_eq_true a,fun a => decide_eq_true a⟩

end Digits

theorem Ground.marginal_code (g : Ground N B μ) (h : TransitiveZF N) (mb : B ∈ N)
    (q : Syntax N B) (c : Word ≃ ℕ) (s : ℕ → Member B)
    (hw : TransitiveZF W) (inc : N ⊆ W) (ms : omegaGraph (fun i => (s i).val) ∈ W) :
    code (((μ.map (q.observe (origin h))).map (sample c.toEmbedding s)).map
      (sampleDigits (weave c))) ∈ reals W := by
  obtain ⟨w,mw,price⟩ := g.lift_price hw inc
  let R := System.segment (fun i => (s i).val)
  let f := sampleDigits (weave c) ∘ (sample c.toEmbedding s ∘ q.observe (origin h))
  have m := (sample_measurable c.toEmbedding s).comp (q.observe_measurable (origin h))
  rw [Cube.map_map _ (sample_measurable _ _) (q.observe_measurable _),
    Cube.map_map _ (sampleDigits_measurable _) m]
  have eq := Digits.weight_eq price f
    ((sampleDigits_continuous _).comp (Digits.sample_continuous h q c s))
    ((sampleDigits_measurable _).comp m) (R := R) (Digits.sample_eq h q c s)
  apply code_of_comparisons hw
  intro n k i j hk hi hj
  have t := Digits.section_term hw (inc (world_mem h mb)) (R := fun _ => R) hk
    (System.segment_term hw ms (Universe.first W n))
  exact ((mw t).lower id hi hj).congr fun u _ => by rw [eq]; rfl

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
