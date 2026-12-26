module

public import Idempotent_Ultrafilters.ForcingNameFormula

/-! # Explicit forcing laws and the semantic characterization of forcing -/

@[expose] public section

namespace Idempotent_Ultrafilters.ForcingName

open Set

universe u v

variable {P : Type u} [Preorder P] {p : P}

namespace Assertion

variable {ι : Type v} {F : ι → Assertion P} {A B : Assertion P}

theorem forces_neg : A.neg.forces p ↔ ∀ q ≤ p, ¬A.forces q := by
  simp [neg,noneOf]

theorem forces_any :
    (any F).forces p ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ i, (F i).forces r := by
  rw [any,forces_neg]
  change (∀ q ≤ p, ¬∀ r ≤ q, ∀ i, ¬(F i).forces r) ↔ _
  simp

theorem forces_all : (all F).forces p ↔ ∀ i, (F i).forces p := by
  change (∀ q ≤ p, ∀ i, ¬(F i).neg.forces q) ↔ _
  simp only [forces_neg,not_forall,exists_prop,not_not]
  constructor
  · exact fun h i => (F i).regular p (fun q hq => h q hq i)
  · exact fun h q hq i => ⟨q,le_rfl,(F i).stronger hq (h i)⟩

theorem forces_both : (A.both B).forces p ↔ A.forces p ∧ B.forces p := by
  simp [both,forces_all,Bool.forall_bool,and_comm]

theorem forces_imp : (A.imp B).forces p ↔ ∀ q ≤ p, A.forces q → B.forces q := by
  rw [imp,forces_neg]
  simp only [forces_both,forces_neg,not_and,not_forall,exists_prop,not_not]
  constructor
  · exact fun h q hq hA => B.regular q fun r hr => h r (hr.trans hq) (A.stronger hr hA)
  · exact fun h q hq hA => ⟨q,le_rfl,h q hq hA⟩

theorem forces_gate {a : P} : (gate a).forces p ↔ ∀ q ≤ p, ∃ r ≤ q, r ≤ a := Iff.rfl

theorem gate_imp {a : P} :
    ((gate a).imp A).forces p ↔ ∀ q ≤ p, q ≤ a → A.forces q := by
  rw [forces_imp]
  constructor
  · exact fun h q hq ha => h q hq (fun r hr => ⟨r,le_rfl,hr.trans ha⟩)
  · intro h q hq he
    apply A.regular
    intro r hr
    obtain ⟨s,hs,ha⟩ := he r hr
    exact ⟨s,hs,h s (hs.trans (hr.trans hq)) ha⟩

theorem any_gate {a : ι → P} :
    (any fun i => (gate (a i)).both (F i)).forces p ↔
      ∀ q ≤ p, ∃ r ≤ q, ∃ i, r ≤ a i ∧ (F i).forces r := by
  rw [forces_any]
  simp only [forces_both]
  constructor
  · intro h q hq
    obtain ⟨r,hr,i,ha,hf⟩ := h q hq
    obtain ⟨s,hs,he⟩ := ha r le_rfl
    exact ⟨s,hs.trans hr,i,he,(F i).stronger hs hf⟩
  · intro h q hq
    obtain ⟨r,hr,i,ha,hf⟩ := h q hq
    exact ⟨r,hr,i,fun s hs => ⟨s,le_rfl,hs.trans ha⟩,hf⟩

end Assertion

namespace Name

open Assertion

theorem forces_membership {x y : Name P} :
    (membership x y).forces p ↔
      ∀ q ≤ p, ∃ r ≤ q, ∃ i, r ≤ y.label i ∧ (equality x (y.sub i)).forces r :=
  any_gate

theorem forces_equality {x y : Name P} :
    (equality x y).forces p ↔
      (∀ i, ∀ q ≤ p, q ≤ x.label i →
        ∀ r ≤ q, ∃ s ≤ r, ∃ j, s ≤ y.label j ∧ (equality (x.sub i) (y.sub j)).forces s) ∧
      (∀ j, ∀ q ≤ p, q ≤ y.label j →
        ∀ r ≤ q, ∃ s ≤ r, ∃ i, s ≤ x.label i ∧ (equality (x.sub i) (y.sub j)).forces s) := by
  cases x
  cases y
  simp only [equality,forces_both,forces_all,gate_imp,any_gate]

end Name

namespace Formula

variable {n : ℕ} {D : Set (Name P)} {e : Fin n → Name P}

theorem forces_ex {φ : Formula (n+1)} :
    (φ.ex.compile D e).forces p ↔
      ∀ q ≤ p, ∃ r ≤ q, ∃ x ∈ D, (φ.compile D (Fin.cons x e)).forces r := by
  simp [compile,Assertion.forces_any]

theorem forces_iff {φ : Formula n} (hd : D.Countable) (hc : ∀ x ∈ D, x.HC)
    (he : ∀ i, e i ∈ D) :
    (φ.compile D e).forces p ↔
      ∀ G, IsFilter G → p ∈ G → Meets G (catalogue D) → φ.sat (model D G) (eval G e) := by
  constructor
  · exact fun hf _ hg hp hm => (truth hg (catalogue_meets hm he)).mpr ⟨p,hp,hf⟩
  · intro h
    apply Assertion.regular
    intro q hq
    obtain ⟨G,hg,hG,hm,ht⟩ := exists_truth_filter q hd hc
    obtain ⟨s,hs,hf⟩ := (ht n φ e he).mp (h G hg (hg.upward hG hq) hm)
    obtain ⟨r,_,hr,hrs⟩ := hg.common hG hs
    exact ⟨r,hr,(φ.compile D e).stronger hrs hf⟩

end Formula
end Idempotent_Ultrafilters.ForcingName
