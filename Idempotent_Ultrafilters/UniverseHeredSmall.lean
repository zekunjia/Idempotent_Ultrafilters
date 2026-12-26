module

public import Idempotent_Ultrafilters.InnerSmall
public import Idempotent_Ultrafilters.RawOrdinals

/-! # Hereditary countability in transitive models -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

/-- A single internally enumerable transitive set contains the object. -/
def HeredSmall (M : Set V) (x : V) : Prop :=
  ∃ A ∈ M, x ∈ A ∧ SmallSet M A ∧ (∀ y ∈ A, y ⊆ A)

variable {M : Set V} {x y : V}

theorem heredSmall_def (h : TransitiveZF M) {k : ℕ} {x : Env k → V} (hx : Term M x) :
    Definable M fun v => HeredSmall M (x v) := by
  unfold HeredSmall
  apply Hierarchy.exValue
  have a := first M k
  exact (hx.weaken.mem a).and ((small_def h a).and (Hierarchy.transitive_def h a))

theorem HeredSmall.mem (hx : HeredSmall M x) (h : TransitiveZF M) : x ∈ M := by
  obtain ⟨_,ha,hx,_⟩ := hx
  exact h.transitive ha hx

theorem HeredSmall.down (hx : HeredSmall M x) (hy : y ∈ x) : HeredSmall M y := by
  obtain ⟨A,ha,hx,hs,ht⟩ := hx
  exact ⟨A,ha,ht x hx hy,hs,ht⟩

theorem HeredSmall.small (hx : HeredSmall M x) : SmallSet M x := by
  obtain ⟨_,_,hx,hs,ht⟩ := hx
  exact hs.subset (ht x hx)

end Idempotent_Ultrafilters.Universe
