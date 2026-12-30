module

public import Idempotent_Ultrafilters.MassLedgerPriceTree

/-! # Strict rational comparisons for internally varying Borel events -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Circuit
open scoped Classical

set_option synthInstance.maxSize 512

variable {N : Set V} {B L : V} {μ : ProbabilityMeasure (Signals N B)}

namespace Price

variable {k : ℕ} {t : Env k → ℕ → Member B} {h : TransitiveZF N}

theorem key_term {b p : Env k → V} {i m n : Env k → ℕ}
    (h : TransitiveZF N) (tb : Term N b) (tp : Term N p)
    (ti : Number N i) (tm : Number N m) (tn : Number N n) :
    Term N fun u => System.GroundMass.key (b u) (p u) (i u) (m u) (n u) :=
  (tb.pair tp h).pair (ti.pair (tm.pair tn h) h) h

theorem Programs.cut (a : Programs h μ L) (mL : L ∈ N)
    (mt : Term N fun u => labels (t u)) {P : Env k → Program N}
    (mp : Term N fun u => (P u).raw) {i : Env k → ℕ} (hi : Number N i) :
    Cut N fun u => μ.toMeasure.real
      (Indexing.project h (t u) ⁻¹' System.GroundMass.body (P u) (i u)) := by
  refine ⟨fun _ _ => measureReal_nonneg,?_⟩
  intro l σ m n hm hn
  have b := mt.reindex σ
  apply ((key_term h b (mp.reindex σ) (hi.reindex σ) hm hn).mem (Term.param mL)).congr
  exact fun u hu => a _ (b.closed u hu) _ _ _ _

theorem Trees.cut (a : Trees h μ L) (mL : L ∈ N)
    (mt : Term N fun u => labels (t u)) {q : Env k → Circuit.Tree ℕ}
    (mq : Term N fun u => Layout.Ground.borelCode (q u)) :
    Cut N fun u => μ.toMeasure.real
      (Indexing.project h (t u) ⁻¹' {z | (q u).holds z.1 z.2}) := by
  refine ⟨fun _ _ => measureReal_nonneg,?_⟩
  intro l σ m n hm hn
  have b := mt.reindex σ
  have p := (raw_term h mq).reindex σ
  apply ((key_term h b p (slot_term h p) hm hn).mem (Term.param mL)).congr
  exact fun u hu => a _ (b.closed u hu) _ ((mq.reindex σ).closed u hu) _ _

theorem series (h : TransitiveZF N) {w : ℕ → ℝ}
    (a : ∀ {l} {i : Env l → ℕ}, Number N i → Cut N fun u => w (i u)) :
    ∃ K ∈ N, ∀ j m n : ℕ,
      ZFSet.pair (nat j) (ZFSet.pair (nat m) (nat n)) ∈ K ↔ frac m n < w j := by
  have b : Internal N (fun x => w (num x)) := fun {_ _} t => a (t.num h)
  obtain ⟨K,mK,e⟩ := b.code h h.infinity
  exact ⟨K,mK,fun j m n => by simpa only [num_nat] using e _ (nat_mem_omega j) m n⟩

end Price

namespace Ground

variable (g : Ground N B μ) (h : TransitiveZF N) (hc : InternalChoice N)
    (hm : N.Countable) (mb : B ∈ N)
    (t : ℕ → ℕ → Member B) (mt : omegaGraph (fun j => Price.labels (t j)) ∈ N)

include g hc hm mb mt

/-- Both the input block and the output gate can vary with the index. -/
theorem program_series (P : ℕ → Program N) (mp : omegaGraph (fun j => (P j).raw) ∈ N)
    (i : ℕ → ℕ) (mi : MapCode N i) :
    ∃ K ∈ N, ∀ j m n : ℕ, ZFSet.pair (nat j) (ZFSet.pair (nat m) (nat n)) ∈ K ↔
      frac m n < μ.toMeasure.real
        (Indexing.project h (t j) ⁻¹' System.GroundMass.body (P j) (i j)) := by
  obtain ⟨L,mL,a,_⟩ := g.borel_prices h hc hm mb
  apply Price.series h
  intro l v hv
  exact a.cut (t := fun u => t (v u)) (P := fun u => P (v u)) (i := fun u => i (v u))
    mL (Diagonal.term h mt hv) (Diagonal.term h mp hv) (Diagonal.term h mi hv)

/-- For an internal sequence of path codes and coordinate blocks, the
entire sequence of lower cuts is one ground set indexed by naturals. -/
theorem borel_series (q : ℕ → Circuit.Tree ℕ)
    (mq : omegaGraph (fun j => Layout.Ground.borelCode (q j)) ∈ N) :
    ∃ K ∈ N, ∀ j m n : ℕ, ZFSet.pair (nat j) (ZFSet.pair (nat m) (nat n)) ∈ K ↔
      frac m n < μ.toMeasure.real
        (Indexing.project h (t j) ⁻¹' {z | (q j).holds z.1 z.2}) := by
  obtain ⟨L,mL,_,a⟩ := g.borel_prices h hc hm mb
  apply Price.series h
  intro l v hv
  exact a.cut (t := fun u => t (v u)) (q := fun u => q (v u))
    mL (Diagonal.term h mt hv) (Diagonal.term h mq hv)

end Ground

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
