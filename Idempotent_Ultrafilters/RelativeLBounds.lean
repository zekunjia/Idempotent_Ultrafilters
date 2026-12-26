module

public import Idempotent_Ultrafilters.RawOrdinals
public import Idempotent_Ultrafilters.UniverseSequence

/-! # Bounds for internal sets of elements in a definable tower -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.RelativeL

open ForcingName Hierarchy

variable {M : Set V} {F : V → V}

/-- The union of the stages indexed by ordinals of the given universe. -/
def tower (M : Set V) (F : V → V) : Set V :=
  {x | ∃ a ∈ M, a.IsOrdinal ∧ x ∈ F a}

theorem tower_def (h : TransitiveZF M) (d : Endomap M F) {k : ℕ}
    {x : Env k → V} (tx : Term M x) :
    Definable M fun v => x v ∈ tower M F := by
  change Definable M fun v => ∃ a ∈ M, a.IsOrdinal ∧ x v ∈ F a
  apply exValue
  exact (ordinal_def h (first M k)).and (tx.weaken.mem (d (first M k)))

theorem tower_sub (h : TransitiveZF M) (d : Endomap M F) : tower M F ⊆ M := by
  rintro x ⟨a,ma,_,hx⟩
  exact h.transitive (d.closed ma) hx

/-- Collection supplies a set of possible indices, not necessarily all
ordinals. Keep just its ordinal part and take the union. No choice of an
index function or continuity assumption on the stages is needed. -/
theorem bound (h : TransitiveZF M) (d : Endomap M F)
    (mono : ∀ {a b : V}, a ⊆ b → F a ⊆ F b)
    (X : V) (mx : X ∈ M) (sub : ∀ x ∈ X, x ∈ tower M F) :
    ∃ a ∈ M, a.IsOrdinal ∧ X ⊆ F a := by
  have test : Definable M (fun v : Env 2 => (v 0).IsOrdinal ∧ v 1 ∈ F (v 0)) :=
    (ordinal_def h (first M 1)).and ((Term.var M 1).mem (d (first M 1)))
  obtain ⟨A,ma,cover⟩ := collect h (R := fun x a => a.IsOrdinal ∧ x ∈ F a) test mx sub
  refine ⟨_,h.unions _ (ordinalPart_mem h ma),?_,?_⟩
  · apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
    refine ⟨ZFSet.IsTransitive.sUnion' (fun _ e => (mem_ordinalPart.mp e).2.isTransitive),?_⟩
    intro y hy
    obtain ⟨b,hb,hy⟩ := ZFSet.mem_sUnion.mp hy
    exact (mem_ordinalPart.mp hb).2.mem hy
  · intro x hx
    obtain ⟨b,hb,ob,hx⟩ := cover x hx
    exact mono (fun _ e => ZFSet.mem_sUnion_of_mem e (mem_ordinalPart.mpr ⟨hb,ob⟩)) hx

end Idempotent_Ultrafilters.Universe.RelativeL
