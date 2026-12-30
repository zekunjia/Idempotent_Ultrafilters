module

public import Idempotent_Ultrafilters.MassLedgerChart
public import Idempotent_Ultrafilters.MassLedgerHit
public import Idempotent_Ultrafilters.MassLedgerLanguage

/-! # Reading a listing of registry addresses at a generic filter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry

open ForcingName Set Words Law.Orbit Circuit
open scoped Classical

variable {N : Set V}

set_option synthInstance.maxSize 512

open MeasureTheory

/-- No internal coding of the enumeration is needed for child closure. -/
theorem listing (h : TransitiveZF N) {s : ℕ → Member (carrier h)}
    (onto : Function.Surjective s) :
    ∃ C : Listing, ∀ i, C.term i = (indexing h).term (s i) := by
  let a := indexing h
  have cl (i j : ℕ) (u : Law.Term) (e : (a.term (s i)).child j = some u) :
      ∃ k, a.term (s k) = u := by
    rw [a.child] at e
    split at e
    · rename_i p
      obtain ⟨k,hk⟩ := onto ⟨_,p⟩
      exact ⟨k,(congrArg a.term hk).trans (Option.some.inj e)⟩
    contradiction
  obtain ⟨C,e⟩ := Listing.of_closed (t := fun i => a.term (s i)) cl
  exact ⟨C,congrFun e⟩

namespace Chart

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))} (c : Chart h₀ hc₀ ν)

/-- Equivalent addresses refine one another, so their answers agree
pointwise on every filter, not merely off a null set. -/
theorem hit_coherent (hm : N.Countable) {H : Set c.model.stage.P}
    {t u : Member (carrier h₀)} (e : (indexing h₀).term t = (indexing h₀).term u) :
    c.model.stage.Hit H (c.yes t.val) ↔ c.model.stage.Hit H (c.yes u.val) := by
  have mono (a b : Member (carrier h₀)) (p : (indexing h₀).term a = (indexing h₀).term b)
      (hit : c.model.stage.Hit H (c.yes a.val)) : c.model.stage.Hit H (c.yes b.val) := by
    have m := c.answer_meaning a
    have n := c.answer_meaning b
    apply hit.mono m.event n.event
    apply m.refines n
    exact (c.coherent_answers hm).mono fun _ h x => (h a b p).symm.trans x
  exact ⟨mono t u e,mono u t e.symm⟩

theorem reading_on_filter (hm : N.Countable)
    {s : ℕ → Member (carrier h₀)} {C : Listing}
    (e : ∀ i, C.term i = (indexing h₀).term (s i))
    {H : Set c.model.stage.P} (gen : c.model.stage.site.GroundGeneric H) {z : Law.Sample}
    (seed : ∀ i, z.1 (numbers.symm i) = true ↔ c.model.stage.Hit H (c.model.atom (nat i)))
    (ans : ∀ i, z.2 i = true ↔ c.model.stage.Hit H (c.yes (s i).val)) :
    ∀ i m, C.tests i z m = true ↔ c.model.stage.Hit H (c.row (s i).val m) := by
  let x : Signals N (carrier h₀)
    | .inl n => z.1 (numbers.symm n)
    | .inr (_,t) => Decidable.decide (c.model.stage.Hit H (c.yes t.val))
  have yes_at (t : Member (carrier h₀)) :
      x (.inr (origin h₀,t)) = true ↔ c.model.stage.Hit H (c.yes t.val) :=
    decide_eq_true_eq.to_iff
  have coh (a b : Member (carrier h₀)) (p : (indexing h₀).term a = (indexing h₀).term b) :
      x (.inr (origin h₀,a)) = x (.inr (origin h₀,b)) :=
    Bool.eq_iff_iff.mpr ((yes_at a).trans ((c.hit_coherent hm p).trans (yes_at b).symm))
  have observed : sample numbers.toEmbedding s
      (((indexing h₀).circuit h₀).observe (origin h₀) x) = z := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change Syntax.shifted (origin h₀) x (numbers i) = z.1 i
      rw [Syntax.shifted_origin]
      exact congrArg z.1 (numbers.symm_apply_apply i)
    exact Bool.eq_iff_iff.mpr ((yes_at _).trans (ans i).symm)
  intro i m
  have a := (indexing h₀).arguments h₀ e (origin h₀) x coh i
  dsimp only at a
  rw [observed] at a
  rw [Listing.tests,e i,a,← (indexing h₀).evaluates h₀]
  exact c.model.hit_test hm (circuit h₀) gen x seed yes_at (s i) m

end Chart

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry
