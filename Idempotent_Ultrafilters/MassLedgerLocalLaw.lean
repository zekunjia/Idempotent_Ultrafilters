module

public import Idempotent_Ultrafilters.MassLedgerChoice

/-! # The same finite truth tables on every listing of the prescribed law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Registry

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))}

open System.GroundMass Indexing
open scoped symmDiff

noncomputable def localDigits (h : TransitiveZF N) (t : Member (carrier h))
    (x : Signals N (carrier h)) :=
  (Sum.elim (fun w => x (.inl (numbers w))) (fun j =>
    Syntax.lookup (origin h) x (if j = 0 then t.val else readAt (wire t.val) (j-1)))) ∘
      Dyadic.weave numbers

theorem coordinates {C : Listing} {s : ℕ → Member (carrier h₀)}
    (eq : ∀ i, C.term i = (indexing h₀).term (s i)) (x : Signals N (carrier h₀))
    (co : ∀ i j : Member (carrier h₀), (indexing h₀).term i = (indexing h₀).term j →
      x (.inr (origin h₀,i)) = x (.inr (origin h₀,j))) (i m : ℕ) :
    localBits C i (project h₀ s x) = localDigits h₀ (s i) x ∧
    C.tests i (project h₀ s x) m = (circuit h₀).test (origin h₀) (s i) m x := by
  have y : sample numbers.toEmbedding s
      (((indexing h₀).circuit h₀).observe (origin h₀) x) = project h₀ s x :=
    Prod.ext (funext fun w => Syntax.shifted_origin h₀ x (numbers w)) rfl
  have a := (indexing h₀).arguments h₀ eq (origin h₀) x co i
  dsimp only at a
  rw [y] at a
  constructor
  · apply congrArg (fun f : Listing.Wire → Bool => f ∘ Dyadic.weave numbers)
    funext w
    rcases w with w|(_|j)
    · rfl
    · simp only [Listing.wires,Sum.elim_inr,ite_true,Syntax.lookup,dite_eq_left (s i).property]
      rfl
    simp only [Listing.wires,Sum.elim_inr,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    exact congrFun (congrArg Prod.snd a) j
  rw [Listing.tests,eq,a,← (indexing h₀).evaluates h₀]
  rfl

theorem local_tables (hc : InternalChoice N) (hm : N.Countable)
    (g : Ground N (carrier h₀) ν) (co : (indexing h₀).Coherent ν) :
    ∃ G ∈ N, Functional G ∧ ∀ (t : Member (carrier h₀)) (m k : ℕ), ∃ u,
      ZFSet.pair (keyAt t.val m k) u ∈ G ∧
      u ∈ System.GroundMass.tables N ∧ FiniteV (leftPart u) ∧ IsClopen (table u) ∧
      IsClopen (localDigits h₀ t ⁻¹' table u) ∧
      ν.toMeasure.real ((localDigits h₀ t ⁻¹' table u) ∆
        {x | (circuit h₀).test (origin h₀) t m x = x (.inr (origin h₀,t))}) < (1/2 : ℝ) ^ k ∧
      ∀ (C : Listing) (s : ℕ → Member (carrier h₀)),
        (∀ i, C.term i = (indexing h₀).term (s i)) → ∀ i, s i = t →
        IsClopen (localBits C i ⁻¹' table u) ∧
        (marginal h₀ ν s).toMeasure.real (discrepancy C i m u) < (1/2 : ℝ) ^ k := by
  obtain ⟨G,mG,funG,ok⟩ := Local.simultaneous h₀ hc hm (mem h₀) g (circuit h₀)
  refine ⟨G,mG,funG,fun t m k => ?_⟩
  obtain ⟨u,gu,mu,fu,cu,ct,err⟩ := ok t m k
  refine ⟨u,gu,mu,fu,cu,ct,err,fun C s eq i ei => ⟨cu.preimage (local_continuous C i),?_⟩⟩
  subst t
  rw [marginal,measureReal_def,ProbabilityMeasure.toMeasure_map,Measure.map_apply
    (project_measurable h₀) (discrepancy_measurable _ _ _ fu)]
  refine lt_of_eq_of_lt (congrArg ENNReal.toReal (measure_congr ?_)) err
  filter_upwards [co] with x h
  obtain ⟨a,b⟩ := coordinates eq x (h _) i m
  simp only [discrepancy,mem_preimage,mem_symmDiff,Listing.equation,mem_ofPred_eq,a,b]
  rfl

end Registry

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
