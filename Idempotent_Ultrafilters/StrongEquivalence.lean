module

public import Idempotent_Ultrafilters.StrongIndices
public import Idempotent_Ultrafilters.StrongConverse
public import Idempotent_Ultrafilters.StrongCore

/-! # Regular strong limits and closed transitive cuts -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

variable {K X Y a b : V}

open Hierarchy

theorem StrongLimit.cut (e : StrongLimit M K) (h : TransitiveZF M)
    (hc : InternalChoice M) : ∃ D, InaccessibleCut M D K := by
  obtain ⟨T,ht,kt⟩ := bounded h e.mem
  obtain ⟨d,hd⟩ := exists_least (P := fun x Z => x ∈ Z) (X := T) (x := K) ⟨ht,kt⟩
  have eq := index_of_least h e.ordinal hd
  refine ⟨_,e.core h hd.1.1 eq ?_⟩
  intro U hu hl
  apply e.small_layer h hc hl
  rw [← eq]
  exact hl.index_strict h hu

theorem strongLimit_iff (h : TransitiveZF M) (hc : InternalChoice M) :
    StrongLimit M K ↔ ∃ D, InaccessibleCut M D K :=
  ⟨fun e => e.cut h hc,fun ⟨_,e⟩ => e.strongLimit h hc⟩

theorem StrongLimit.initial (e : StrongLimit M K)
    (ha : a ∈ K) : ¬ ∃ f ∈ M, Functional f ∧ ∀ j ∈ K, ∃ i ∈ a, ZFSet.pair i j ∈ f := by
  rintro ⟨f,hf,hu,cover⟩
  obtain ⟨b,hb,bd⟩ := e.regular _ ha f hf hu
  obtain ⟨i,hi,hp⟩ := cover b hb
  exact ZFSet.mem_irrefl _ (bd i hi b hb hp)

end Idempotent_Ultrafilters.Universe
