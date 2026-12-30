module

public import Idempotent_Ultrafilters.RegularLebesgueApproximation

/-! # Borel hulls with a fair-coin null gap

Both complements of the lower cores and the open upper approximants
are coded over the model. In particular, the countable sequence of
approximants, and not just each of its entries separately, is internal.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue

open ForcingName Set MeasureTheory

variable {M : Set V} {A : Mixed.Family} {s : ℕ → V}

/-- A code for a countable intersection of open sets, read on all
sequences, not only on the model's binary sequences. -/
def CodedG (M : Set V) (U : Set (ℕ → Bool)) : Prop :=
  ∃ r ∈ reals M, ∀ x, Sample.GCode r (bits x) ↔ x ∈ U

/-- The completion criterion on Cantor space: an internally coded
Fσ minorant and Gδ majorant whose difference has measure zero.
Inclusions involving A are asserted on the intended domain. -/
structure BorelHulls (M : Set V) (A : Mixed.Family) (F G : Set (ℕ → Bool)) : Prop where
  lowerCode : CodedG M Fᶜ
  upperCode : CodedG M G
  lower : IsGδ Fᶜ
  upper : IsGδ G
  inside : ∀ x, bits x ∈ reals M → x ∈ F → bits x ∈ A
  outside : ∀ x, bits x ∈ reals M → bits x ∈ A → x ∈ G
  nested : F ⊆ G
  null : coin (G \ F) = 0

private theorem entry_mem (h : TransitiveZF M) (ms : omegaGraph s ∈ M)
    (j : ℕ) : s j ∈ M :=
  (Diagonal.term h ms (a := fun _ : Env 0 => j)
    (Term.param (nat_mem_model h j))).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem to_hulls (h : TransitiveZF M) (dc : DependentChoice M)
    (ms : omegaGraph s ∈ M) (e : ∀ j, enough M A j (s j)) :
    BorelHulls M A (hull M s true) (hull M s false)ᶜ := by
  have sign (b : Bool) (x : ℕ → Bool) (m : bits x ∈ reals M) (hx : x ∈ hull M s b) :
      bits x ∈ A ↔ b = true := by
    obtain ⟨j,u⟩ := mem_iUnion.mp hx
    have v := (e j).1 b
    exact v.sign (((v.closed h (entry_mem h ms j)).mem_body m).mp u)
  refine ⟨complement_code h ms true,complement_code h ms false,
    hull_open_inter M s true,hull_open_inter M s false,
    fun x m hx => (sign true x m hx).mpr rfl,
    fun x m a b => Bool.false_ne_true ((sign false x m b).mp a),?_,gap_null e⟩
  intro x yes no
  obtain ⟨i,u⟩ := mem_iUnion.mp yes
  obtain ⟨j,v⟩ := mem_iUnion.mp no
  exact disjoint_left.mp (opposite h dc (entry_mem h ms i) (entry_mem h ms j)
    ((e i).1 true) ((e j).1 false)) u v

theorem envelopes (h : TransitiveZF M) (dc : DependentChoice M)
    (ma : family A ∈ M) (r : Regular M A) :
    ∃ s : ℕ → V, omegaGraph s ∈ M ∧
      (∀ j, enough M A j (s j)) ∧
      (∀ j, coin.real (uncovered M (s j)) ≤ Mass.frac 1 j) ∧
      BorelHulls M A (hull M s true) (hull M s false)ᶜ := by
  obtain ⟨s,ms,e⟩ := obtain_sequence h dc ma r
  exact ⟨s,ms,e,fun j => bound (e j),to_hulls h dc ms e⟩

end Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue
