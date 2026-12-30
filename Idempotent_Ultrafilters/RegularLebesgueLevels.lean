module

public import Idempotent_Ultrafilters.LawRegularCompact
public import Idempotent_Ultrafilters.UniverseBinary
public import Idempotent_Ultrafilters.UniverseFiniteSize
public import Idempotent_Ultrafilters.UniverseProjectPair

/-! # Counting live prefixes in the transitive model

A finite word is represented by its set of ones, bounded by its length.
The internal cardinality of these finite sets of words agrees with the
dyadic level count, without any enumeration of the model's reals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue

open ForcingName Set
open scoped Classical

variable {M : Set V} {k : ℕ}

def fits (K : Mixed.Family) (n : ℕ) (Y : Set ℕ) :=
  ∃ X ∈ K, ∀ i < n, i ∈ X ↔ i ∈ Y

def shadow (M : Set V) (K : Bool → Mixed.Family) (n : ℕ) : Mixed.Family :=
  {Y ∈ reals M | (∀ i ∈ Y, i < n) ∧ ∃ b, fits (K b) n Y}

private def support {n : ℕ} (w : Fin n → Bool) : Set ℕ :=
  {i | ∃ hi : i < n, w ⟨i,hi⟩ = true}

private theorem digit {n : ℕ} (w : Fin n → Bool) (i : ℕ) (hi : i < n) :
    i ∈ support w ↔ w ⟨i,hi⟩ = true :=
  ⟨fun ⟨_,a⟩ => a,fun a => ⟨hi,a⟩⟩

theorem count (h : TransitiveZF M) (K : Bool → Mixed.Family) (n : ℕ) :
    vsize (family (shadow M K n)) = (live K n).card := by
  have inj : Function.Injective (fun w : Fin n → Bool => real (support w)) := by
    intro w u eq
    funext i
    exact Bool.eq_iff_iff.mpr ((digit w i i.isLt).symm.trans
      ((Set.ext_iff.mp (real_inj eq) i).trans (digit u i i.isLt)))
  rw [vsize,← Set.ncard_coe_finset,← Set.ncard_image_of_injective _ inj]
  congr 1
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨Y,⟨_,bound,b,X,mx,eq⟩,rfl⟩ := mem_family_iff.mp hz
    let w : Fin n → Bool := fun i => Decidable.decide (i.val ∈ Y)
    have ok : Matches w X := fun i => (eq _ i.isLt).trans decide_eq_true_iff.symm
    refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,X,mx,ok⟩,congrArg real ?_⟩
    ext i
    exact ⟨fun ⟨_,e⟩ => of_decide_eq_true e,fun m => ⟨bound _ m,decide_eq_true m⟩⟩
  · rintro _ ⟨w,mw,rfl⟩
    obtain ⟨_,b,X,mx,e⟩ := Finset.mem_filter.mp mw
    have bd : support w ⊆ Iio n := fun _ ⟨hi,_⟩ => hi
    exact mem_family.mpr ⟨Two.finite_real h ((finite_Iio _).subset bd),fun _ m => bd m,
      b,X,mx,fun i hi => (e ⟨i,hi⟩).trans (digit w i hi).symm⟩

def side (M : Set V) (z : V) (b : Bool) : Mixed.Family :=
  {X ∈ reals M | real X ∈ PairProjection.part b z}

theorem coord {z : Env k → V} (h : TransitiveZF M) (hz : Term M z) (b : Bool) :
    Term M fun v => PairProjection.part b (z v) := by
  cases b
  · exact hz.leftPart h
  · exact hz.rightPart h

theorem fits_def (h : TransitiveZF M) {z : Env k → V} {n : Env k → ℕ}
    {a : Env k → Set ℕ} (hz : Term M z) (b : Bool) (hn : Number M n) (ha : RealTerm M a) :
    Definable M fun v => fits (side M (z v) b) (n v) (a v) := by
  have d : Definable M fun v => ∃ X ∈ reals M, real X ∈ PairProjection.part b (z v) ∧
      ∀ i < n v, i ∈ X ↔ i ∈ a v := by
    apply exReal h
    have x := (first M k).toReal h
    apply (x.mem (coord h hz b).weaken).and
    apply allNat h
    have i := (first M (k+1)).num h
    exact ((i.mem hn.lift.lift).congr fun _ _ => nat_mem).imp
      ((FilterTest.digit i x.weaken).iff (FilterTest.digit i ha.weaken.weaken))
  exact d.congr fun _ _ =>
    ⟨fun ⟨X,m,e,p⟩ => ⟨X,⟨m,e⟩,p⟩,fun ⟨X,⟨m,e⟩,p⟩ => ⟨X,m,e,p⟩⟩

theorem live_number (h : TransitiveZF M) {z : Env k → V} {n : Env k → ℕ}
    (hz : Term M z) (hn : Number M n) :
    Number M fun v => (live (side M (z v)) (n v)).card := by
  simp_rw [← count h]
  apply vsize_term h
  unfold shadow
  apply Rel.familyAbstraction h
  have y := (first M k).toReal h
  apply Definable.and
  · apply allNat h
    have i := (first M (k+1)).num h
    exact (FilterTest.digit i y.weaken).imp
      ((i.mem hn.lift.lift).congr fun _ _ => nat_mem)
  simp only [Bool.exists_bool]
  exact (fits_def h hz.weaken false hn.lift y).or (fits_def h hz.weaken true hn.lift y)

end Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue
