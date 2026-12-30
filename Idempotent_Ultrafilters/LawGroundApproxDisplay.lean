module

public import Idempotent_Ultrafilters.LawGroundApproxWires

/-! # From the internal selector to the original equation at each slot -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512


open scoped symmDiff

variable (d : System N W v R) {f : ℕ → Position N} (C : Listing)

def localBits (i : ℕ) (z : Law.Sample) : ℕ → Bool := C.wires i z ∘ Dyadic.weave numbers

def test (i m : ℕ) : Set (ℕ → Bool) :=
  (fun z => z ∘ (Dyadic.weave numbers).symm) ⁻¹' C.check i m

theorem test_measurable (i m : ℕ) : MeasurableSet (test C i m) :=
  (Law.Cube.cut_measurable _) (C.check_measurable i m)

theorem local_continuous (i : ℕ) : Continuous (localBits C i) :=
  continuous_pi fun _ => (continuous_apply _).comp (C.wires_continuous i)

theorem local_read (i m : ℕ) :
    localBits C i ⁻¹' test C i m = C.equation i m := by
  unfold test
  rw [preimage_comp.symm]
  have h : (fun z => z ∘ (Dyadic.weave numbers).symm) ∘ localBits C i = C.wires i := by
    funext z j
    simp only [Function.comp_apply,localBits,Equiv.apply_symm_apply]
  rw [h,C.read_check]

variable {C}

noncomputable def sampler (f : ℕ → Position N) := sample numbers.toEmbedding (Position.label d ∘ f)

theorem displays (l : Position.Lists f C) (i : ℕ) :
    Displays d (dictionary d (address (f i))) (localBits C i ∘ sampler d f) := by
  intro j
  have cases : (∃ n, j = n+n) ∨ ∃ n, j = n+n+1 := by
    by_cases e : j % 2 = 0
    · exact Or.inl ⟨j/2, by omega⟩
    · exact Or.inr ⟨j/2, by omega⟩
  rcases cases with ⟨n,rfl⟩|⟨n,rfl⟩
  · rw [even]
    simp only [localBits,Function.comp_apply,Dyadic.weave_even,Listing.wires,
      Sum.elim_inl,sampler,sample,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
    exact d.seed_visible n
  rw [odd]
  simp only [localBits,Function.comp_apply,Dyadic.weave_odd,Listing.wires,Sum.elim_inr]
  cases n with
  | zero =>
    rw [slot_root]
    exact d.answer_visible _
  | succ n =>
    rw [slot_child,← l.next]
    cases h : C.index i n with
    | none =>
      simpa only [Option.map_none,Option.getD_none,Nat.casesOn,Listing.answers,h,
        Bool.false_eq_true,ofPred_false] using! d.visible_empty
    | some j =>
      simp only [Option.map_some,Option.getD_some,Listing.answers,h]
      exact d.answer_visible _

noncomputable def goal (a : V) (m : ℕ) := Mass.diff (constant d.stage.X)
  (toggle (row N (coords N d.H) a m) (d.answer a))

theorem goal_meaning (l : Position.Lists f C) (i m : ℕ) :
    d.Meaning (goal d (Position.label d (f i)).val m) (sampler d f ⁻¹' C.equation i m) := by
  let a := Position.label d (f i)
  apply (toggle_meaning (Visible.row d a m).meaning (d.answer_visible a).meaning).compl.congr
  filter_upwards [l.interprets d] with y hy
  change (¬ ((y (.inr (a,some m)) = true ∧ ¬y (.inr (a,none)) = true) ∨
    (y (.inr (a,none)) = true ∧ ¬y (.inr (a,some m)) = true))) ↔
      C.tests i (sampler d f y) m = y (.inr (a,none))
  rw [sampler,hy i m]
  conv => rhs; rw [Bool.eq_iff_iff]
  change _ ↔ (y (.inr (a,some m)) = true ↔ y (.inr (a,none)) = true)
  tauto

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass
