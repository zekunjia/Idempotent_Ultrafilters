module

public import Idempotent_Ultrafilters.MassMaskGroup
public import Idempotent_Ultrafilters.MassCylinderPull
public import Idempotent_Ultrafilters.UniverseProjectPair

/-! # Mask action on assignments with base and indexed coordinates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName
open scoped symmDiff

variable {M : Set V} {H a b g k x z : V}

/-- Natural coordinates and ordered pairs are disjoint: transitivity of
a natural containing the singleton of the first entry would put the
first entry in the pair itself. -/
theorem pair_not_omega (a b : V) : ZFSet.pair a b ∉ ZFSet.omega := by
  intro hp
  obtain ⟨n,en⟩ := mem_omega.mp hp
  have hs : ({a} : V) ∈ nat n := by
    rw [en]
    exact ZFSet.mem_pair.mpr (Or.inl rfl)
  obtain ⟨j,hj,ej⟩ := mem_nat_iff.mp hs
  have ha : a ∈ nat j := by rw [ej,ZFSet.mem_singleton]
  obtain ⟨i,hi,ei⟩ := mem_nat_iff.mp ha
  have mem : a ∈ ZFSet.pair a b := en ▸ mem_nat_iff.mpr ⟨i,hi.trans hj,ei⟩
  apply ZFSet.mem_irrefl a
  rcases ZFSet.mem_pair.mp mem with e|e
  · have u : a ∈ ({a} : V) := ZFSet.mem_singleton.mpr rfl
    rwa [← e] at u
  · have u : a ∈ ({a,b} : V) := ZFSet.mem_pair.mpr (Or.inl rfl)
    rwa [← e] at u

def coords (M : Set V) (H : V) : V := ZFSet.omega ∪ ZFSet.prod (masks M) H

theorem coords_term (h : TransitiveZF M) {n : ℕ} {w : Env n → V} (hw : Term M w) :
    Term M fun v => coords M (w v) :=
  (Term.param h.infinity).join ((Term.param (masks_mem h)).product hw h) h

theorem coords_mem (h : TransitiveZF M) (mh : H ∈ M) : coords M H ∈ M :=
  (coords_term h (Term.param mh)).closed Fin.elim0 (fun i => Fin.elim0 i)

@[simp] theorem nat_coords (M : Set V) (H : V) (i : ℕ) : nat i ∈ coords M H :=
  ZFSet.mem_union.mpr (Or.inl (nat_mem_omega i))

theorem pair_coords (ha : a ∈ masks M) (hb : b ∈ H) : ZFSet.pair a b ∈ coords M H :=
  ZFSet.mem_union.mpr (Or.inr (ZFSet.pair_mem_prod.mpr ⟨ha,hb⟩))

theorem mem_coords : z ∈ coords M H ↔
    (∃ i, nat i = z) ∨ ∃ a ∈ masks M, ∃ b ∈ H, z = ZFSet.pair a b := by
  rw [coords,ZFSet.mem_union,mem_omega,ZFSet.mem_prod]

/-- On the base the mask flips bits; elsewhere it translates the first
index by symmetric difference. -/
noncomputable def turn (M : Set V) (H g x : V) : V :=
  ZFSet.sep (fun z => (z ∈ ZFSet.omega ∧ z ∈ x ∆ g) ∨
    (z ∉ ZFSet.omega ∧ ZFSet.pair (g ∆ leftPart z) (rightPart z) ∈ x)) (coords M H)

theorem turn_term (h : TransitiveZF M) {n : ℕ} {w u y : Env n → V}
    (hw : Term M w) (hu : Term M u) (hy : Term M y) :
    Term M fun v => turn M (w v) (u v) (y v) := by
  have t := first M n
  have j := t.mem (Term.param h.infinity)
  exact (coords_term h hw).comprehend h (fun v z => (z ∈ ZFSet.omega ∧ z ∈ y v ∆ u v) ∨
    (z ∉ ZFSet.omega ∧ ZFSet.pair (u v ∆ leftPart z) (rightPart z) ∈ y v))
    ((j.and (t.mem (hy.weaken.symmetric hu.weaken h))).or
      (j.neg.and (((hu.weaken.symmetric (t.leftPart h) h).pair (t.rightPart h) h).mem hy.weaken)))

theorem turn_map (h : TransitiveZF M) (mh : H ∈ M) (hg : g ∈ masks M) :
    Endomap M (turn M H g) :=
  fun hx => turn_term h (Term.param mh) (Term.param (mem_masks.mp hg).1) hx

theorem turn_subset : turn M H g x ⊆ coords M H :=
  fun _ hz => (ZFSet.mem_sep.mp hz).1

theorem turn_into (h : TransitiveZF M) (mh : H ∈ M) (hg : g ∈ masks M) :
    ∀ x ∈ internalPower M (coords M H), turn M H g x ∈ internalPower M (coords M H) :=
  fun _ hx => mem_internalPower.mpr
    ⟨Endomap.closed (turn_map h mh hg) (mem_internalPower.mp hx).1,turn_subset⟩

@[simp] theorem nat_turn (i : ℕ) : nat i ∈ turn M H g x ↔ nat i ∈ x ∆ g := by
  simp [turn]

theorem pair_turn (ha : a ∈ masks M) (hb : b ∈ H) :
    ZFSet.pair a b ∈ turn M H g x ↔ ZFSet.pair (g ∆ a) b ∈ x := by
  simp [turn,pair_coords ha hb,pair_not_omega]

theorem turn_comp (h : TransitiveZF M) (hg : g ∈ masks M) (_hk : k ∈ masks M) (x : V) :
    turn M H g (turn M H k x) = turn M H (g ∆ k) x := by
  ext z
  by_cases hz : z ∈ coords M H
  · rcases mem_coords.mp hz with ⟨i,rfl⟩|⟨a,ha,b,hb,rfl⟩
    · simp only [nat_turn,mem_symm]
      tauto
    · rw [pair_turn ha hb,pair_turn (mask_xor h hg ha) hb,pair_turn ha hb,
        ← symm_assoc k g a,symm_comm k g]
  · exact iff_of_false (fun e => hz (turn_subset e)) (fun e => hz (turn_subset e))

theorem turn_empty (hx : x ∈ internalPower M (coords M H)) : turn M H ∅ x = x := by
  ext z
  by_cases hz : z ∈ coords M H
  · rcases mem_coords.mp hz with ⟨i,rfl⟩|⟨a,ha,b,hb,rfl⟩
    · rw [nat_turn,symm_empty]
    · rw [pair_turn ha hb,symm_comm,symm_empty]
  · exact iff_of_false (fun e => hz (turn_subset e)) (fun e => hz ((mem_internalPower.mp hx).2 e))

theorem turn_involution (h : TransitiveZF M) (hg : g ∈ masks M)
    (hx : x ∈ internalPower M (coords M H)) : turn M H g (turn M H g x) = x := by
  rw [turn_comp h hg hg,symm_self,turn_empty hx]

theorem turn_cylinder (h : TransitiveZF M) (mh : H ∈ M) (hg : g ∈ masks M) :
    ∀ A ∈ cylinder M (coords M H),
      inverse (internalPower M (coords M H)) (turn M H g) A ∈ cylinder M (coords M H) := by
  apply inverse_cylinder_single h (coords_mem h mh) (turn_map h mh hg) (turn_into h mh hg)
  intro z hz
  rcases mem_coords.mp hz with ⟨i,rfl⟩|⟨a,ha,b,hb,rfl⟩
  · refine ⟨nat i,nat_coords M H i,?_⟩
    intro x _ y _ e
    rw [nat_turn,nat_turn,mem_symm,mem_symm,e]
  · refine ⟨_,pair_coords (mask_xor h hg ha) hb,?_⟩
    intro x _ y _ e
    rwa [pair_turn ha hb,pair_turn ha hb]

end Idempotent_Ultrafilters.Universe.Mass
