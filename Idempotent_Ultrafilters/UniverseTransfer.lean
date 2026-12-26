module

public import Idempotent_Ultrafilters.UniverseMixed

/-! # Transfer to larger universes with the same sets of natural numbers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

def HasFree (M : Set V) : Prop :=
  ∃ W, family W ∈ M ∧ Mixed.FreeOn (reals M) W

def HasIdempotent (M : Set V) : Prop :=
  ∃ D, family D ∈ M ∧ Mixed.FreeOn (reals M) D ∧ Mixed.IdempotentOn (reals M) D

def HasWitness (M : Set V) : Prop :=
  ∃ W, family W ∈ M ∧ Mixed.FreeOn (reals M) W ∧ Mixed.AvoidsOn (reals M) W

variable {M N : Set V}

theorem transfer (hM : TransitiveZF M) (hsub : M ⊆ N) (he : reals M = reals N)
    (hn : ¬ HasIdempotent M) {W : Mixed.Family} (hw : family W ∈ M)
    (hf : Mixed.FreeOn (reals M) W) :
    family W ∈ N ∧ Mixed.FreeOn (reals N) W ∧
      Mixed.AvoidsOn (reals M) W ∧ Mixed.AvoidsOn (reals N) W := by
  have h : Mixed.AvoidsOn (reals M) W :=
    fun D hd hi hdef => hn ⟨D,comprehension hM hw hdef,hd,hi⟩
  exact ⟨hsub hw,he ▸ hf,h,he ▸ h⟩

theorem contrast (hM : TransitiveZF M) (hsub : M ⊆ N) (he : reals M = reals N)
    (hn : ¬ HasIdempotent M) (h : HasFree M) :
    HasWitness N ∧ ∀ D, family D ∈ N → Mixed.FreeOn (reals N) D →
      Mixed.IdempotentOn (reals N) D → family D ∉ M ∧ ¬ Mixed.AvoidsOn (reals N) D := by
  obtain ⟨W,hw,hf⟩ := h
  obtain ⟨hw',hf',_,ha⟩ := transfer hM hsub he hn hw hf
  exact ⟨⟨W,hw',hf',ha⟩,fun D _ hd hi =>
    ⟨fun hm => hn ⟨D,hm,he.symm ▸ hd,he.symm ▸ hi⟩,Mixed.self_fails_on hd hi⟩⟩

end Idempotent_Ultrafilters.Universe
