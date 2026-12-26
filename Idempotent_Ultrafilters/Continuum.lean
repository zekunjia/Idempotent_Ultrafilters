module

public import Idempotent_Ultrafilters.SelectorLaw
public import Idempotent_Ultrafilters.EnumerationSequence
public import Mathlib.SetTheory.Cardinal.Continuum

/-! # The cardinal content of short well-orders -/

@[expose] public section

namespace Idempotent_Ultrafilters

open Set Cardinal Ordinal MeasureTheory

namespace Bases

theorem Short.continuum {R : OrderRel} (h : Short R) :
    Cardinal.continuum.{0} = ℵ₁ := by
  have : Std.Trichotomous R :=
    ⟨fun a b ha hb => ((h.trich a b).resolve_left ha).resolve_right hb⟩
  have : WellFounded R := h.wf
  have : IsWellOrder (Set ℕ) R := IsWellOrder.mk
  apply le_antisymm _ aleph_one_le_continuum
  by_contra! he
  rw [← mk_set_nat,← card_type R] at he
  have lt : ord ℵ₁ < type R := (ord_strictMono he).trans_le
    (by rw [card_type]; exact ord_le_type R)
  let a := enum R ⟨ord ℵ₁,lt⟩
  have e : (typein R a).card ≤ ℵ₀ := by
    rw [card_typein]
    exact le_aleph0_iff_set_countable.mpr (h.small a)
  unfold a at e
  rw [typein_enum R lt,card_ord] at e
  exact aleph0_lt_aleph_one.not_ge e

theorem short_iff : (∃ R : OrderRel, Short R) ↔ Cardinal.continuum.{0} = ℵ₁ := by
  refine ⟨fun ⟨_,h⟩ => h.continuum,fun h => ?_⟩
  obtain ⟨r,w,ht⟩ := exists_ord_eq (Set ℕ)
  refine ⟨r,w.wf,fun a b => ?_,fun h₁ h₂ => _root_.trans h₁ h₂,fun x => ?_⟩
  · by_cases ha : r a b
    · exact .inl ha
    by_cases hb : r b a
    · exact .inr (.inr hb)
    exact .inr (.inl (w.trichotomous _ _ ha hb))
  have e := card_typein_lt x ht
  rw [card_typein] at e
  rw [mk_set_nat,h,lt_aleph_one_iff] at e
  exact le_aleph0_iff_set_countable.mp e

end Bases

theorem Enumeration.covering_iff_ch :
    (∃ G, IsFilter G ∧ ∀ a, Meets G (contains a)) ↔ Cardinal.continuum.{0} = ℵ₁ :=
  covering_iff.trans Bases.short_iff

end Idempotent_Ultrafilters
