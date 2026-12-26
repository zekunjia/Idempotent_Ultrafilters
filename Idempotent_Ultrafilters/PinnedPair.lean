module

public import Idempotent_Ultrafilters.PinnedPairRows
public import Idempotent_Ultrafilters.ComparePinned

/-!
# Signed cylinder witnesses from pairs of pinned readings

The readings may live in different earlier models. A support realizing
both profiles in the common outer model makes both readings applicable
to that same support. The ideal then combines the two errors by union.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set Binary
open Law (Tests Sample Realizes JointFinite)
open scoped symmDiff

def SignedCylinder (J : Mixed.Family) (A Y : Set ℕ) : Bool → Prop
  | true => (high ⁻¹' Y) \ A ∈ J
  | false => (high ⁻¹' Y) ∩ A ∈ J

variable {W B C : Set V} {J w u q r : Mixed.Family} {A A' X Y : Set ℕ}
    {b c : Bool} {F : Tests} {s t : Sample}

theorem SignedCylinder.xor (e : SignedCylinder J A Y b) (e' : SignedCylinder J A' Y c)
    (h : TransitiveZF W) (hj : EndpointIdeal W J) (ha : A ∈ reals W) (ha' : A' ∈ reals W)
    (hy : Y ∈ reals W) : SignedCylinder J (A ∆ A') Y (b ^^ c) := by
  have m := preimage_real h (high_mem h) hy
  have d := symm_real h ha ha'
  cases b <;> cases c
  all_goals
    first
    | apply hj.downward _ (inter_mem_reals h m d) _ (hj.union _ e _ e')
    | apply hj.downward _ (diff_real h m d) _ (hj.union _ e _ e')
    intro i
    simp only [mem_union,mem_inter_iff,mem_sdiff,mem_symmDiff]
    tauto

theorem Pinned.signed (p : Pinned W B J w q) (h : TransitiveZF B)
    (ha : A ∈ reals B) (hy : Y ∈ reals W) (hu : Pseudo w Y) (e : A ∈ q ↔ b = true) :
    SignedCylinder J A Y b := by
  cases b with
  | true => exact (p.decides A ha Y hy hu).mp (e.mpr rfl)
  | false =>
    have hca := compl_mem_reals h ha
    have neq : A ∉ q := fun he => Bool.false_ne_true (e.mp he)
    have k := (p.decides _ hca Y hy hu).mp ((p.free.either A ha).resolve_left neq)
    simpa only [SignedCylinder,Cylinder,sdiff_eq,compl_compl] using k

theorem Pinned.paired_sign (p : Pinned W B J w q) (p' : Pinned W C J u r)
    (h : TransitiveZF W) (hj : EndpointIdeal W J)
    (hb : TransitiveZF B) (hc : TransitiveZF C) (sb : B ⊆ W) (sc : C ⊆ W)
    (ha : A ∈ reals B) (ha' : A' ∈ reals C) (eb : A ∈ q ↔ b = true) (ec : A' ∈ r ↔ c = true)
    (ls : ListsFilter F s w) (lt : ListsFilter F t u) (hy : Y ∈ reals W)
    (es : Realizes F s Y) (et : Realizes F t Y) :
    SignedCylinder J (A ∆ A') Y (b ^^ c) :=
  (p.signed hb ha hy (ls.pseudo es) eb).xor (p'.signed hc ha' hy (lt.pseudo et) ec)
    h hj (sb ha) (sc ha') hy

theorem Pinned.paired_witness (p : Pinned W B J w q) (p' : Pinned W C J u r)
    (h : TransitiveZF W) (hj : EndpointIdeal W J)
    (hb : TransitiveZF B) (hc : TransitiveZF C) (sb : B ⊆ W) (sc : C ⊆ W)
    (ha : A ∈ reals B) (ha' : A' ∈ reals C) (eb : A ∈ q ↔ b = true) (ec : A' ∈ r ↔ c = true)
    (ls : ListsFilter F s w) (lt : ListsFilter F t u)
    (hs : ProfileRows W F s) (ht : ProfileRows W F t) (hx : X ∈ reals W)
    (hf : JointFinite F X s t) :
    ∃ Y ∈ reals W, Y ⊆ X ∧ Y.Infinite ∧ Realizes F s Y ∧ Realizes F t Y ∧
      SignedCylinder J (A ∆ A') Y (b ^^ c) := by
  obtain ⟨Y,hy,sub,es,et⟩ := hs.common ht h hx hf
  exact ⟨Y,hy,sub,es.1,es,et,p.paired_sign p' h hj hb hc sb sc ha ha' eb ec ls lt hy es et⟩

end Idempotent_Ultrafilters.Universe
