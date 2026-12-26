module

public import Idempotent_Ultrafilters.StrongDescentOrder
public import Idempotent_Ultrafilters.FragmentChoice

/-!
# Descent of regular strong limits

An inner well-order of an externally small set can be enumerated below
the same height, by bounding the minimal labels of its points. In the
constructible inner model the required choice principle is a theorem.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V} {K X : V}

theorem BelowSize.descend (s : BelowSize M K X) (e : StrongLimit M K)
    (h : TransitiveZF M) (hn : TransitiveZF N) (sub : N ⊆ M)
    (mk : K ∈ N) (hc : InternalChoice N) (mx : X ∈ N) : BelowSize N K X := by
  obtain ⟨L,ml,ord⟩ := hc.wellOrder hn mx
  exact ord.small_of_bounded hn mx ml mk e.ordinal
    (fun _ mf fn => e.bound h (sub mx) s (sub mf) fn)

/-- The inner model only needs to contain the height and to well-order
its own power sets. Choice in the ambient universe is not required. -/
theorem StrongLimit.descend (e : StrongLimit M K) (h : TransitiveZF M)
    (hn : TransitiveZF N) (sub : N ⊆ M) (mk : K ∈ N) (hc : InternalChoice N) :
    StrongLimit N K := by
  refine ⟨mk,e.ordinal,e.infinite,fun a ha f mf => e.regular a ha f (sub mf),?_⟩
  intro a ha X mx power
  obtain ⟨Y,my,outer⟩ := h.power _ (h.transitive e.mem ha)
  have inc : X ⊆ Y := by
    intro x hx
    obtain ⟨inside,small⟩ := (power x).mp hx
    exact (outer x).mpr ⟨sub inside,small⟩
  exact ((e.strong a ha Y my outer).subset inc).descend e h hn sub mk hc mx

open RelativeL in
theorem StrongLimit.constructible (e : StrongLimit M K) (h : TransitiveZF M) :
    StrongLimit (build M ∅) K := by
  have tr : (∅ : V).IsTransitive := by intro _ he; simp at he
  have z := build_zf h h.empty tr
  exact e.descend h z (build_sub h h.empty) (ordinals h tr e.mem e.ordinal)
    (Fragment.constructible_choice z (Fragment.constructible_fixed h))

end Idempotent_Ultrafilters.Universe
