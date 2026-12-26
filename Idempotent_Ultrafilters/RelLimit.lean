module

public import Idempotent_Ultrafilters.UniverseProduct
public import Idempotent_Ultrafilters.UniverseSelective

/-! # Limits of coded families over a transitive domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Rel

open Set

variable {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

structure IsUF (M : Set V) (u : Mixed.Family) : Prop where
  internal : family u ∈ M
  subset : u ⊆ reals M
  univ : univ ∈ u
  empty : ∅ ∉ u
  upward : ∀ {X Y}, X ∈ u → Y ∈ reals M → X ⊆ Y → Y ∈ u
  inter : ∀ {X Y}, X ∈ u → Y ∈ u → X ∩ Y ∈ u
  either : ∀ X ∈ reals M, X ∈ u ∨ Xᶜ ∈ u

def Seq (M : Set V) (f : ℕ → Mixed.Family) :=
  omegaGraph (fun i => family (f i)) ∈ M

def Limits (M : Set V) (p r : Mixed.Family) (f : ℕ → Mixed.Family) :=
  ∀ A ∈ reals M, A ∈ r ↔ {i | A ∈ f i} ∈ p

def point (M : Set V) (n : ℕ) : Mixed.Family := {A ∈ reals M | n ∈ A}

theorem of_free (hu : family u ∈ M) (hf : Mixed.FreeOn (reals M) u) : IsUF M u :=
  ⟨hu,hf.subset,hf.univ,hf.empty,hf.upward,hf.inter,hf.either⟩

theorem IsUF.nonempty (hu : IsUF M u) {A} (ha : A ∈ u) : A.Nonempty :=
  nonempty_iff_ne_empty.mpr (fun e => hu.empty (e ▸ ha))

theorem IsUF.compl_iff (hu : IsUF M u) {A : Set ℕ} (ha : A ∈ reals M) :
    Aᶜ ∈ u ↔ A ∉ u :=
  ⟨fun e g => hu.empty (by simpa using hu.inter g e), (hu.either _ ha).resolve_left⟩

theorem IsUF.separate (hu : IsUF M u) (hv : IsUF M v) (hne : u ≠ v) :
    ∃ A ∈ u, Aᶜ ∈ v := by
  by_contra! h
  apply hne
  ext A
  constructor
  · exact fun ha => (hv.either _ (hu.subset ha)).resolve_right (h A ha)
  · exact fun ha => (hu.either _ (hv.subset ha)).resolve_right fun e =>
      h _ e (by simpa)

end Rel


end Idempotent_Ultrafilters.Universe
