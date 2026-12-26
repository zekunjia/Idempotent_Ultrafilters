module

public import Idempotent_Ultrafilters.FragmentFiltersAddition

/-! # Parameter-free set-theoretic sentences for free and idempotent ultrafilters

The quantifiers over reals range over the domain's own subsets of ω.
No external enumeration or parameter for a power set is used.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Filter
open FilterTest (members members_family)

variable {n : ℕ} {x : Env n → V}

theorem familyCode (t : Expr x) : Test fun _ v => family (members (x v)) = x v := by
  apply (ball t (fun _ _ y => y ⊆ ZFSet.omega) ((top n).sub Expr.omega)).congr
  intro _ v _
  constructor
  · intro e
    apply ZFSet.ext
    intro y
    rw [mem_family_iff]
    constructor
    · rintro ⟨X,hX,rfl⟩
      exact hX
    · intro hy
      obtain ⟨X,rfl⟩ := subset_omega_iff.mp (e y hy)
      exact ⟨X,hy,rfl⟩
  · intro h y hy
    rw [← h] at hy
    obtain ⟨X,_,rfl⟩ := mem_family_iff.mp hy
    exact real_subset_omega X

private theorem closedPair (t : Expr x) :
    Test fun M v => ∀ X ∈ reals M, ∀ Y ∈ reals M, X ∈ members (x v) →
      (X ⊆ Y → Y ∈ members (x v)) ∧ (Y ∈ members (x v) → X ∩ Y ∈ members (x v)) := by
  apply allReal
  apply allReal
  have X := (top n).toReal.weaken
  have Y := (top (n+1)).toReal
  have f := t.weaken.weaken
  have i := (top (n+2)).num
  have u := digit i X.weaken
  have v := digit i Y.weaken
  apply (X.mem f).imp
  apply Test.and
  · apply Test.imp _ (Y.mem f)
    apply (allNat (fun _ w i => i ∈ asReal (drop w 0) → i ∈ asReal (w 0))
      (u.imp v)).congr
    exact fun _ _ _ => ⟨fun e _ a => e _ a,fun e _ a => e a⟩
  · apply (Y.mem f).imp
    exact (by_digits (fun w i => i ∈ asReal (drop w 0) ∧ i ∈ asReal (w 0)) (u.and v)).mem f

private theorem decided (t : Expr x) :
    Test fun M v => ∀ X ∈ reals M, X ∈ members (x v) ∨ Xᶜ ∈ members (x v) := by
  apply allReal
  have X := (top n).toReal
  apply (X.mem t.weaken).or
  exact (by_digits (fun v i => i ∉ asReal (v 0))
    (digit (top (n+1)).num X.weaken).neg).mem t.weaken

private theorem nonprincipal (t : Expr x) :
    Test fun _ v => ∀ i : ℕ, {i} ∉ members (x v) := by
  apply allNat
  have e := (top (n+1)).num.eq (top n).num.weaken
  exact ((by_digits (fun v i => i = num (v 0))
    (e.congr fun _ _ _ => nat_inj.eq_iff)).mem t.weaken).neg

theorem freeOn (t : Expr x) :
    Test fun M v => ∃ W, family W = x v ∧ Mixed.FreeOn (reals M) W := by
  have full : Test fun _ v => Set.univ ∈ members (x v) := by
    have e : real Set.univ = ZFSet.omega := ZFSet.ext fun y => by simp [mem_real_iff,mem_omega]
    exact (Expr.omega.mem t).congr fun _ _ _ => by simp [members,e]
  have proper : Test fun _ v => ∅ ∉ members (x v) :=
    (Expr.empty.mem t).neg.congr fun _ _ _ => by simp [members]
  apply ((familyCode t).and (full.and (proper.and ((closedPair t).and
    ((decided t).and (nonprincipal t)))))).congr'
  filter_upwards [down,t.closed] with M u mt v hv
  have sub : members (x v) ⊆ reals M := fun _ hy => u (mt v hv) hy
  constructor
  · rintro ⟨e,a,b,c,d,f⟩
    exact ⟨members (x v),e,sub,a,b,fun hx hy => (c _ (sub hx) _ hy hx).1,
      fun hx hy => (c _ (sub hx) _ (sub hy) hx).2 hy,d,f⟩
  · rintro ⟨W,e,h⟩
    rw [← e,members_family]
    exact ⟨rfl,h.univ,h.empty,fun _ _ _ hy hx => ⟨h.upward hx hy,h.inter hx⟩,h.either,h.free⟩

theorem idemTest (t : Expr x) : Test fun M v => IdemTest M (x v) := by
  unfold IdemTest
  apply allReal
  have X := (top n).toReal
  apply (X.mem t.weaken).iff
  have j := (top (n+1)).num
  have k := add (top (n+2)).num j.weaken
  have s := by_digits (fun v i => i + num (v 0) ∈ asReal (drop v 0))
    (digit k X.weaken.weaken)
  exact (by_digits (fun v j => real {i | i + j ∈ asReal (v 0)} ∈ x (drop v))
    (s.mem t.weaken.weaken)).mem t.weaken

theorem freeIdempotent (t : Expr x) :
    Test fun M v => ∃ W, family W = x v ∧ Mixed.FreeOn (reals M) W ∧
      Mixed.IdempotentOn (reals M) W := by
  apply ((freeOn t).and (idemTest t)).congr
  intro M v _
  constructor
  · rintro ⟨⟨W,e,hf⟩,hi⟩
    exact ⟨W,e,hf,idemTest_family.mp (e.symm ▸ hi)⟩
  · rintro ⟨W,e,hf,hi⟩
    exact ⟨⟨W,e,hf⟩,e ▸ idemTest_family.mpr hi⟩

theorem Test.sentence {P : Set V → Prop} (t : Test fun M (_ : Env 0) => P M) :
    ∃ φ : Formula 0, ∀ M, TransitiveZF M → (P M ↔ φ.sat M Fin.elim0) := by
  obtain ⟨φ,a⟩ := t
  exact ⟨φ,fun M h => at_zf a h _ (fun i => Fin.elim0 i)⟩

theorem free_sentence :
    ∃ φ : Formula 0, ∀ M, TransitiveZF M → (HasFree M ↔ φ.sat M Fin.elim0) := by
  apply Test.sentence
  exact (exValue (fun M (_ : Env 0) z => ∃ W, family W = z ∧ Mixed.FreeOn (reals M) W)
    (freeOn (top 0))).congr fun _ _ _ =>
      ⟨fun ⟨_,hz,W,e,h⟩ => ⟨W,e.symm ▸ hz,h⟩,fun ⟨W,hz,h⟩ => ⟨_,hz,W,rfl,h⟩⟩

theorem idempotent_sentence :
    ∃ φ : Formula 0, ∀ M, TransitiveZF M → (HasIdempotent M ↔ φ.sat M Fin.elim0) := by
  apply Test.sentence
  exact (exValue (fun M (_ : Env 0) z => ∃ W, family W = z ∧ Mixed.FreeOn (reals M) W ∧
    Mixed.IdempotentOn (reals M) W) (freeIdempotent (top 0))).congr fun _ _ _ =>
      ⟨fun ⟨_,hz,W,e,h⟩ => ⟨W,e.symm ▸ hz,h⟩,fun ⟨W,hz,h⟩ => ⟨_,hz,W,rfl,h⟩⟩

end Idempotent_Ultrafilters.Universe.Fragment
