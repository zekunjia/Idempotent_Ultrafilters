module

public import Idempotent_Ultrafilters.IdealIdempotent
public import Idempotent_Ultrafilters.ArrayRecord
public import Idempotent_Ultrafilters.RawAlignment

/-! # The ordered finite-word equation for the ideal readout -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.EndpointIdeal

open ForcingName Set

open Words Arrays Binary

variable {M : Set V} {G : Set (Reservoir M)} {J : Mixed.Family} {A : Set ℕ}

/-- Discarding the unused binary code zero does not change any decision. -/
theorem read_mask (hj : EndpointIdeal M J) (h : TransitiveZF M) (g : Generic G)
    (a : A ∈ reals M) :
    mask A ∈ mask '' idealRead M J G ↔ A ∈ idealRead M J G := by
  refine ⟨?_,fun m => ⟨A,m,rfl⟩⟩
  rintro ⟨B,b,e⟩
  have u := hj.read_free h g
  exact u.upward (u.inter b (positive_numbers h u)) a fun n hn =>
    (mask_eq.mp e n (Nat.ne_of_gt hn.2)).mp hn.1

theorem read_section (hj : EndpointIdeal M J) (h : TransitiveZF M) (g : Generic G)
    (a : A ∈ reals M) (s : Word) :
    sec (mask A) s ∈ mask '' idealRead M J G ↔ shift A (encode s) ∈ idealRead M J G := by
  have b := block_real h a (encode s)
  rw [section_mask,hj.read_mask h g b]
  have u := hj.read_free h g
  have l := (hj.read_low h g (tail_mem_reals h (high (encode s)+1))).mpr
    ((g.base h).tails _)
  exact ⟨fun x => u.upward x (shift_mem h a _) fun _ y => y.2,fun y => u.inter l y⟩

/-- The outer set is a family of words and the inner test uses ordered
gluing, not an unconditional union of two finite sets. -/
theorem ordered_words (hj : EndpointIdeal M J) (h : TransitiveZF M)
    (dc : DependentChoice M) (g : Generic G) {W : Mask} (w : numbers W ∈ reals M) :
    let q := mask '' idealRead M J G
    W ∈ q ↔ {s | sec W s ∈ q} ∈ q := by
  dsimp only
  have e : {s | sec W s ∈ mask '' idealRead M J G} =
      mask (traceOf (idealRead M J G) (numbers W)) := by
    ext s
    have t := hj.read_section h g w s
    rw [mask_numbers] at t
    exact t
  rw [e,hj.read_mask h g (hj.trace_internal h dc g w)]
  have t := hj.read_mask h g w
  rw [mask_numbers] at t
  exact t.trans (hj.read_idem h dc g _ w)

end Idempotent_Ultrafilters.Universe.EndpointIdeal
