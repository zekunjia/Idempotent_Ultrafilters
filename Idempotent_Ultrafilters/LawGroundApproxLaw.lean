module

public import Idempotent_Ultrafilters.LawGroundApproxGraph

/-! # Uniform error bounds and independence of the presenting addresses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512


open scoped symmDiff
open LiteralCharge

noncomputable def walk (q : Position N) : List ℕ → Position N
  | [] => q
  | n::l => ((walk q l).child n).getD q

theorem rooted (q : Position N) :
    ∃ (C : Listing) (f : ℕ → Position N), Position.Lists f C ∧ f 0 = q := by
  let f (i : ℕ) := walk q (Encoding.path i)
  let idx (i n : ℕ) := ((f i).child n).map (fun _ => Encoding.extend i n)
  have e (i n) : (idx i n).map f = (f i).child n := by
    have ext : f (Encoding.extend i n) = ((f i).child n).getD q := by
      simp [f,Encoding.path_extend,walk]
    unfold idx
    cases h : (f i).child n <;> simp [ext,h]
  obtain ⟨C,l,_⟩ := Position.listing e
  exact ⟨C,f,l,rfl⟩

variable (d : System N W v R) {C L : Listing} {f g : ℕ → Position N}

def discrepancy (C : Listing) (i m : ℕ) (t : V) : Set Law.Sample :=
  (localBits C i ⁻¹' table t) ∆ C.equation i m

theorem discrepancy_measurable (C : Listing) (i m : ℕ) {t : V} (a : FiniteV (leftPart t)) :
    MeasurableSet (discrepancy C i m t) :=
  (local_continuous C i).measurable ((clopen a).isClosed.measurableSet) |>.symmDiff
    ((local_read C i m) ▸ (local_continuous C i).measurable (test_measurable C i m))

theorem bounds (l : Position.Lists f C) (i m k : ℕ) :
    let t := result d (address (f i)) m k
    t ∈ tables N ∧ FiniteV (leftPart t) ∧
      (d.law.map (sampler d f)).toMeasure.real (discrepancy C i m t) < (1/2 : ℝ) ^ k := by
  have a := goal_meaning d l i m
  rw [← local_read,← preimage_comp] at a
  have md := (dictionary_term d (Term.param
    (d.model.transitive (addresses_mem d.model) (address_mem (f i) d.model)))).closed
    Fin.elim0 (fun j => Fin.elim0 j)
  obtain ⟨mt,ft,err⟩ := (displays d l i).approximates md (test_measurable C i m) a k
  rw [result_address]
  refine ⟨mt,ft,?_⟩
  have ms : Measurable (sampler d f) := sample_measurable _ _
  rw [measureReal_def,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply ms (discrepancy_measurable C i m ft),discrepancy,← local_read,
    ← preimage_symmDiff,← preimage_comp]
  exact err

theorem reading {i j : ℕ} (a : ∀ n, C.term n = (f n).term)
    (b : ∀ n, L.term n = (g n).term) (eq : C.term i = L.term j) (z : Coordinate N → Bool) :
    localBits C i (observe d f z) = localBits L j (observe d g z) := by
  have bit {r s} (e : C.term r = L.term s) :
      (observe d f z).2 r = (observe d g z).2 s := by
    apply congrArg z
    apply congrArg Sum.inr
    refine Prod.ext rfl ?_
    exact Subtype.ext ((a r).symm.trans (e.trans (b s)))
  have ans : C.answers i (observe d f z) = L.answers j (observe d g z) := by
    funext n
    have child (A : Listing) (k : ℕ) : (A.term k).child n = (A.index k n).map A.term := by
      rw [Listing.term,A.base.child,A.child,Option.map_map]
      rfl
    have e := (child C i).symm.trans ((congrArg (fun t => t.child n) eq).trans (child L j))
    rw [Listing.answers,Listing.answers]
    cases x : C.index i n <;> cases y : L.index j n <;>
      simp only [x,y,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none] at e ⊢
    · contradiction
    · contradiction
    exact bit (Option.some.inj e)
  funext r
  simp only [localBits,Function.comp_apply,Listing.wires]
  cases Dyadic.weave numbers r with
  | inl => rfl
  | inr n =>
    cases n with
    | zero => exact bit eq
    | succ n => exact congrFun ans n

theorem discrepancy_eq {i j : ℕ} (a : ∀ n, C.term n = (f n).term)
    (b : ∀ n, L.term n = (g n).term) (eq : C.term i = L.term j) (m : ℕ) (t : V) :
    observe d f ⁻¹' discrepancy C i m t = observe d g ⁻¹' discrepancy L j m t := by
  have h : localBits C i ∘ observe d f = localBits L j ∘ observe d g :=
    funext (reading d a b eq)
  have e : test C i m = test L j m := by rw [test,test,Listing.check,Listing.check,eq]
  rw [discrepancy,discrepancy,← local_read,← local_read,
    ← preimage_symmDiff,← preimage_symmDiff,← preimage_comp,← preimage_comp,h,e]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass
