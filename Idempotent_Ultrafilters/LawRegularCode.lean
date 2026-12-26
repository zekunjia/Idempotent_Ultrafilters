module

public import Idempotent_Ultrafilters.LawRegularWeights
public import Idempotent_Ultrafilters.MassActive
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Coding arbitrary binary laws by a real

A single set of natural numbers records the rational lower cuts of the
probabilities of the finite words. All comparisons can be recovered in
every transitive model containing that real.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic

open ForcingName Mass Track MeasureTheory Set

abbrev CantorLaw := ProbabilityMeasure (ℕ → Bool)

def front (n : ℕ) (x : ℕ → Bool) : Fin n → Bool := fun i => x i.val

theorem front_measurable (n : ℕ) : Measurable (front n) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

noncomputable def weights (ν : CantorLaw) : Weights :=
  fun n b => (ν : Measure (ℕ → Bool)).real (front n ⁻¹' {b})

def word (c : ℕ) (x : ℕ → Bool) : Prop :=
  ∀ i < size c, x i = true ↔ entry c i = 1

theorem word_exists {n : ℕ} (b : Fin n → Bool) :
    ∃ c, size c = n ∧ ∀ x, word c x ↔ front n x = b := by
  let s (i : ℕ) := if h : i < n then (b ⟨i,h⟩).toNat else 0
  obtain ⟨c,ec,t⟩ := node_exists s n
  refine ⟨c,ec,fun x => ?_⟩
  unfold word
  rw [ec,funext_iff]
  have e (i : ℕ) (hi : i < n) : entry c i = 1 ↔ b ⟨i,hi⟩ = true := by
    rw [t _ hi]
    simp [s,hi]
  constructor
  · intro h i
    exact Bool.eq_iff_iff.mpr ((h i.val i.isLt).trans (e i.val i.isLt))
  · intro h i hi
    exact (show x i = b ⟨i,hi⟩ from h ⟨i,hi⟩) ▸ (e i hi).symm

noncomputable def weight (ν : CantorLaw) (c : ℕ) : ℝ :=
  (ν : Measure (ℕ → Bool)).real {x | word c x}

def code (ν : CantorLaw) : Set ℕ :=
  {z | ∃ c i j, Bases.cell c (Bases.cell i j) = z ∧ frac i j < weight ν c}

theorem code_mem (ν : CantorLaw) (c i j : ℕ) :
    Bases.cell c (Bases.cell i j) ∈ code ν ↔ frac i j < weight ν c := by
  constructor
  · rintro ⟨d,k,l,e,u⟩
    obtain ⟨rfl,v⟩ := Bases.cell_injective e
    obtain ⟨rfl,rfl⟩ := Bases.cell_injective v
    exact u
  · exact fun u => ⟨c,i,j,rfl,u⟩

variable {M : Set V} {H : V} {ν : CantorLaw} {k : ℕ} {a : Env k → ℕ}

theorem weight_cut (h : TransitiveZF M) (mν : code ν ∈ reals M) (ha : Number M a) :
    Cut M (fun v => weight ν (a v)) where
  nonneg _ _ := measureReal_nonneg
  lower σ _ _ i j := by
    have t := FilterTest.digit (numbered h (ha.reindex σ) (numbered h i j))
      (Term.param (mem_reals.mp mν))
    exact t.congr fun _ _ => code_mem ..


noncomputable def shard (M : Set V) (H : V) (c : ℕ) : V :=
  ZFSet.sep (fun x => ∀ i < size c, nat i ∈ x ↔ entry c i = 1) (world M H)

theorem shard_term (h : TransitiveZF M) (mh : H ∈ M) (ha : Number M a) :
    Term M fun v => shard M H (a v) := by
  refine (Term.param (world_mem h mh)).comprehend h
    (fun v x => ∀ i < size (a v), nat i ∈ x ↔ entry (a v) i = 1) ?_
  apply allNat h
  have i := (first M (k+1)).num h
  refine ((i.mem (size_def h ha.lift.lift)).congr fun _ _ => nat_mem).imp ?_
  exact (i.mem (first M k).weaken).iff
    (((entry_def h ha.lift.lift i).eq (Term.param (nat_mem_model h 1))).congr
      fun _ _ => nat_inj.eq_iff)

theorem shard_mem (h : TransitiveZF M) (mh : H ∈ M) (c : ℕ) :
    shard M H c ∈ M :=
  (shard_term h mh (a := fun _ : Env 0 => c) (Term.param (nat_mem_model h c))).closed
    Fin.elim0 (fun i => Fin.elim0 i)

end Idempotent_Ultrafilters.Universe.Dyadic
