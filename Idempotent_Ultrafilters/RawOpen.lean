module

public import Idempotent_Ultrafilters.RawIdeal

/-! # Ground descriptions of open tests on generic filters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

variable {k : ℕ}

abbrev Test (M : Set V) (k : ℕ) := Env k → Set (Reservoir M) → Prop

/-- An open test is witnessed on some member of a generic filter.
The set of witnessing conditions is uniformly definable in the ground. -/
def OpenTest (M : Set V) {k : ℕ} (T : Test M k) : Prop :=
  ∃ F : Env k → V → Prop,
    Definable M (fun v : Env (k+1) => F (drop v) (v 0)) ∧
    (∀ v, (∀ i, v i ∈ M) → ∀ G, Generic G →
      (T v G ↔ ∃ p ∈ G, F v (real p.val)))

namespace OpenTest

variable {T U : Test M k}

theorem const {P : Env k → Prop} (hd : Definable M P) :
    OpenTest M (fun v _ => P v) := by
  refine ⟨fun v _ => P v,hd.reindex Fin.succ,fun _ _ _ hg => ?_⟩
  obtain ⟨p,hp⟩ := hg.1.inhabited
  exact ⟨fun he => ⟨p,hp,he⟩,fun ⟨_,_,he⟩ => he⟩

theorem congr (ht : OpenTest M T)
    (he : ∀ v, (∀ i, v i ∈ M) → ∀ G, Generic G → (T v G ↔ U v G)) : OpenTest M U := by
  obtain ⟨F,hd,hf⟩ := ht
  exact ⟨F,hd,fun v hv G hg => (he v hv G hg).symm.trans (hf v hv G hg)⟩

end OpenTest

end Idempotent_Ultrafilters.Universe
