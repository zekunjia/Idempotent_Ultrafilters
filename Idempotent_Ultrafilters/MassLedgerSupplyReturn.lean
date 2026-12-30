module

public import Idempotent_Ultrafilters.MassLedgerSupplyReturnBase
public import Idempotent_Ultrafilters.MassLedgerRegistryEnumeration

/-! # The supplied literal law has all simultaneous registry returns -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace SupplyReturn

private theorem measurable_returns {B : V} (q : Syntax N B) (U : Set ℕ)
    (F : Finset (Member (masks N) × Member B)) :
    MeasurableSet {y : Signals N B | {m ∈ U | ∀ p ∈ F, q.test p.1 p.2 m y = y (.inr p)}.Infinite} := by
  simp only [Set.infinite_iff_exists_gt,mem_ofPred_eq]
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun k => ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun m => ?_
  rw [ofPred_and,ofPred_and]
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.const _) ?_) (MeasurableSet.const _)
  simp only [ofPred_forall]
  exact MeasurableSet.biInter F.finite_toSet.countable fun p _ =>
    measurableSet_eq_fun (q.test_measurable p.1 p.2 m) (measurable_pi_apply _)

variable (d : System N W v R)

private theorem recur (hm : N.Countable) (hu : univ ∈ v)
    {f : ℕ → Position N} {C : Listing} (l : Position.Lists f C)
    (idx : Member (carrier d.model) → ℕ)
    (eq : ∀ t, C.term (idx t) = (indexing d.model).term t) :
    (circuit d.model).Recurs (supplied d) v := by
  intro U hU F
  rw [supplied_eq]
  apply (ae_map_iff (feed_measurable d).aemeasurable
    (measurable_returns (circuit d.model) U F)).mpr
  let lift (p : Member (masks N) × Member (carrier d.model)) := (p.1,idx p.2)
  have shifts := (ae_ball_iff F.finite_toSet.countable).mpr fun p _ => seed d p.1
  filter_upwards [d.recurrence_tests hU (l.interprets d) (F.image lift),
    LiteralCharge.evaluate_eq d hm hu,shifts] with b ret ev sh
  refine Set.Infinite.mono ?_ ret
  intro m hm
  refine ⟨hm.1,fun p hp => ?_⟩
  let z := view d f p.1 b
  have read : C.tests (idx p.2) z m = z.2 (idx p.2) :=
    hm.2 _ (Finset.mem_image_of_mem lift hp)
  have a := arguments d l ev p.1 (sh p hp) p.2 (idx p.2) (eq p.2)
  change (z.1,C.answers (idx p.2) z) = _ at a
  rw [Listing.tests,eq,a] at read
  change ((indexing d.model).circuit d.model).test p.1 p.2 m (feed d b) = _
  rw [(indexing d.model).evaluates]
  exact read.trans (answer d l ev p.1 p.2 (idx p.2) (eq p.2))

end SupplyReturn

/-- A countable external list of positions is enough. The same list is
used at every mask, so the simultaneous returns survive duplication. -/
theorem supplied_returns (d : System N W v R) (hm : N.Countable) (hu : univ ∈ v) :
    (indexing d.model).Returns (supplied d) v := by
  let _ := LiteralCharge.countable_positions hm
  obtain ⟨t⟩ := nonempty d.model
  let _ : Nonempty (Position N) := ⟨representative d.model t⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (Position N)
  let idx (i n : ℕ) := ((f i).child n).map (Function.surjInv hf)
  have next (i n : ℕ) : (idx i n).map f = (f i).child n := by
    unfold idx
    cases (f i).child n <;> simp [Function.surjInv_eq hf]
  obtain ⟨C,l,_⟩ := Position.listing next
  let pick := Function.surjInv hf ∘ representative d.model
  have eq (t) : C.term (pick t) = (indexing d.model).term t := by
    simp only [l.eq,pick,Function.comp_apply,Function.surjInv_eq hf,rep_eq]
  have r : ((indexing d.model).circuit d.model).Recurs (supplied d) v :=
    SupplyReturn.recur d hm hu l pick eq
  simpa only [Syntax.Recurs,Indexing.evaluates,Indexing.Returns] using r

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry
