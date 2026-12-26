module

public import Idempotent_Ultrafilters.LevelShort
public import Mathlib.Basic.Denumerable

/-!
# Coding presentations by well-orders on the natural numbers

Every countable order of levels embeds as an initial segment of a
countably infinite well-order by appending a copy of the usual order
on the natural numbers. Transporting that sum along an enumeration
provides a real code without a separate domain predicate.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

def L (r : Set ℕ) (i j : ℕ) : Prop := Bases.cell i j ∈ r

structure NatOrder (r : Set ℕ) : Prop where
  irrefl : ∀ i, ¬ L r i i
  trans : ∀ i j k, L r i j → L r j k → L r i k
  trich : ∀ i j, L r i j ∨ i = j ∨ L r j i
  minimal : ∀ X : Set ℕ, (∃ i, i ∈ X) → ∃ i ∈ X, ∀ j ∈ X, ¬ L r j i

namespace NatOrder

variable {r : Set ℕ}

noncomputable abbrev order (h : NatOrder r) : LinearOrder ℕ := by
  classical
  letI : IsStrictTotalOrder ℕ (L r) :=
    { irrefl := h.irrefl
      trans := h.trans
      trichotomous := fun i j a b => ((h.trich i j).resolve_left a).resolve_right b }
  exact linearOrderOfSTO (L r)

theorem wf (h : NatOrder r) : @WellFoundedLT ℕ h.order.toLT :=
  WellFounded.wellFounded_iff_has_min.mpr h.minimal

theorem of_wellOrder (h : IsWellOrder ℕ (L r)) : NatOrder r where
  irrefl := irrefl_of (L r)
  trans := IsTrans.trans
  trich := trichotomous_of (L r)
  minimal := h.wf.has_min

end NatOrder

def EarlierCode (r : Set ℕ) (h : NatOrder r) (X Y : Set ℕ) : Prop :=
  @ComesFirst ℕ h.order h.wf (Universe.real X) (Universe.real Y)

theorem pad (I : Type) [LinearOrder I] [WellFoundedLT I] [Countable I] :
    ∃ r : Set ℕ, NatOrder r ∧ Nonempty (InitialSeg (α := I) (· < ·) (L r)) := by
  let _ := Encodable.ofCountable (I ⊕ ℕ)
  let _ := Denumerable.ofEncodableOfInfinite (I ⊕ ℕ)
  let e := Denumerable.eqv (I ⊕ ℕ)
  let R : (I ⊕ ℕ) → (I ⊕ ℕ) → Prop := Sum.Lex (· < ·) (· < ·)
  let r := {k | ∃ i j, Bases.cell i j = k ∧ R (e.symm i) (e.symm j)}
  have read (i j : ℕ) : L r i j ↔ R (e.symm i) (e.symm j) := by
    constructor
    · rintro ⟨a,b,eq,hr⟩
      obtain ⟨rfl,rfl⟩ := Bases.cell_injective eq
      exact hr
    · exact fun hr => ⟨i,j,rfl,hr⟩
  let iso : R ≃r L r := ⟨e,by intro a b; rw [read,e.symm_apply_apply,e.symm_apply_apply]⟩
  have wo : IsWellOrder ℕ (L r) := iso.symm.toRelEmbedding.isWellOrder
  exact ⟨r,NatOrder.of_wellOrder wo,
    ⟨(InitialSeg.leAdd (· < ·) (· < ·)).trans iso.toInitialSeg⟩⟩

theorem rel_code (X Y : Set ℕ) : Rel X Y ↔ ∃ r : Set ℕ, ∃ h : NatOrder r, EarlierCode r h X Y := by
  constructor
  · rintro ⟨I,o,w,c,h⟩
    obtain ⟨r,hr,⟨f⟩⟩ := pad I
    exact ⟨r,hr,@ComesFirst.mono I ℕ o hr.order w hr.wf _ _ h f⟩
  · rintro ⟨r,h,e⟩
    exact ⟨ℕ,h.order,h.wf,inferInstance,e⟩

end Idempotent_Ultrafilters.Constructible
