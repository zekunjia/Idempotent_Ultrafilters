module

public import Idempotent_Ultrafilters.MassCircuitCompile

/-! # Closure and profile readings on grafted subterms -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

variable (C : Listing)

theorem child (i m : ℕ) : (C.term i).child m = (C.index i m).map C.term := by
  rw [Listing.term,C.base.child,C.child,Option.map_map]
  rfl

namespace Tree

def Within : Tree Law.Term → Prop
  | .zero | .bit _ => True
  | .ask t => t ∈ range C.term
  | .nor f => ∀ m, (f m).Within

theorem within_fill (i : ℕ) (q : Tree ℕ) : Within C (fill (C.term i) q) := by
  induction q with
  | zero | bit => trivial
  | ask n =>
    rw [fill,child]
    cases e : C.index i n with
    | none => trivial
    | some j => exact ⟨j,rfl⟩
  | nor f ih => exact ih

theorem within_down (E : Encoding) {q} (h : Within C q) (m : ℕ) : Within C (down E q m) := by
  cases q with
  | zero | bit => trivial
  | ask t =>
    obtain ⟨i,rfl⟩ := h
    exact within_fill C i _
  | nor f => exact h m

end Tree

namespace Encoding

variable (E : Encoding)

theorem within_walk (i : ℕ) (l : List ℕ) : Tree.Within C (E.walk (C.term i) l) := by
  induction l with
  | nil => exact ⟨i,rfl⟩
  | cons m l ih => exact Tree.within_down C E ih m

theorem within_node (i k : ℕ) : Tree.Within C (E.node (C.term i) k) :=
  E.within_walk C i _

end Encoding

noncomputable def profile (z : Sample) (t : Law.Term) :=
  if a : t ∈ range C.term then z.2 a.choose else false

theorem profile_at (z : Sample) (hz : Consistent C z.2) (i : ℕ) :
    profile C z (C.term i) = z.2 i := by
  have h : C.term i ∈ range C.term := ⟨i,rfl⟩
  rw [profile,dite_eq_left h]
  exact hz _ _ h.choose_spec

theorem read_children (z : Sample) (hz : Consistent C z.2) (i : ℕ) :
    (fun n => (((C.term i).child n).map (profile C z)).getD false) = C.answers i z := by
  funext n
  rw [child,Listing.answers]
  cases C.index i n <;> simp [profile_at C z hz]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
