module

public import Idempotent_Ultrafilters.PureChoices
public import Idempotent_Ultrafilters.PureStems

/-!
# Simultaneous selection for definable requirements

All finite stems bounded by a selected index admit witnesses containing
the entire later part of the chosen set. The numerical version restricts
these requests to singleton stems.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Pure

open ForcingName Set

variable {M : Set V} {w : Mixed.Family}

theorem select_stems (h : TransitiveZF M) (hc : InternalChoice M) (hw : family w ∈ M)
    (hs : SelectiveOn M w) {P : Set ℕ → Set ℕ → Prop} (hp : StemTest M P)
    (he : ∀ s : Set ℕ, s.Finite → ∃ B ∈ w, P s B) :
    ∃ A ∈ w, ∀ i ∈ A, ∀ s ⊆ Iic i, ∃ B ∈ w, P s B ∧ ∀ j ∈ A, i < j → j ∈ B := by
  obtain ⟨T,ht,ht'⟩ := stem_table h hp
  have total (s : Set ℕ) (hfin : s.Finite) :
      ∃ B ∈ w, ZFSet.pair (real s) (real B) ∈ T := by
    obtain ⟨B,hB,hB'⟩ := he s hfin
    exact ⟨B,hB,(ht' s (Two.finite_real h hfin) B (hs.1.subset hB)).mpr hB'⟩
  obtain ⟨A,ha,ha'⟩ := stems h hc hw hs ht total
  refine ⟨A,ha,fun i hi s sub => ?_⟩
  obtain ⟨B,hB,hB',tail⟩ := ha' i hi s sub
  have sm := Two.finite_real h ((finite_Iic i).subset sub)
  exact ⟨B,hB,(ht' s sm B (hs.1.subset hB)).mp hB',tail⟩

theorem select_numbers (h : TransitiveZF M) (hc : InternalChoice M) (hw : family w ∈ M)
    (hs : SelectiveOn M w) {P : ℕ → Set ℕ → Prop}
    (hp : ∀ {k : ℕ} {i : Env k → ℕ} {b : Env k → Set ℕ}, Number M i → RealTerm M b →
      Definable M fun e => P (i e) (b e))
    (he : ∀ i, ∃ B ∈ w, P i B) :
    ∃ A ∈ w, ∀ i ∈ A, ∃ B ∈ w, P i B ∧ ∀ j ∈ A, i < j → j ∈ B := by
  obtain ⟨A,ha,ha'⟩ := select_stems h hc hw hs (NumberTest.stem h (P := P) hp)
    (fun s _ => number_exists hs.1 he s)
  refine ⟨A,ha,fun i hi => ?_⟩
  obtain ⟨B,hB,hB',tail⟩ := ha' i hi {i} (singleton_subset_iff.mpr self_mem_Iic)
  exact ⟨B,hB,hB' i rfl,tail⟩

end Idempotent_Ultrafilters.Universe.Pure
