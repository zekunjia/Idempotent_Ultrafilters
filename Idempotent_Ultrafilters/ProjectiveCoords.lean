module

public import Idempotent_Ultrafilters.ProjectiveStages

/-! # Coordinates of the initial segment of a term-indexed cube -/

@[expose] public section

open Set

namespace Idempotent_Ultrafilters.Law.Cube

variable {I Z G : Type*}

/-- Every stage has all the initial coordinates Z, and one G-indexed family
of additional coordinates for each term in the current set. -/
def coords (Z G : Type*) (s : Set I) : Set (Z ⊕ G × I) :=
  {x | Sum.elim (fun _ => True) (fun p => p.2 ∈ s) x}

@[simp] theorem inl_coords (z : Z) (s : Set I) :
    Sum.inl z ∈ coords Z G s := trivial

@[simp] theorem inr_coords (g : G) (i : I) (s : Set I) :
    Sum.inr (g, i) ∈ coords Z G s ↔ i ∈ s := Iff.rfl

theorem coords_mono {s t : Set I} (h : s ⊆ t) : coords Z G s ⊆ coords Z G t := by
  rintro (z | ⟨g, i⟩) e
  · exact trivial
  · exact h e

theorem coords_univ : coords Z G (univ : Set I) = univ := by
  ext x
  cases x <;> exact iff_of_true trivial trivial

def baseIndex (s : Set I) (z : Z) : coords Z G s := ⟨.inl z, trivial⟩

def allIndex (x : Z ⊕ G × I) : coords Z G (univ : Set I) :=
  ⟨x, by rw [coords_univ]; trivial⟩

end Idempotent_Ultrafilters.Law.Cube
