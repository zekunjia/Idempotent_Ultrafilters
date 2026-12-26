module

public import Idempotent_Ultrafilters.TreeCube
public import Idempotent_Ultrafilters.Representation

/-!
# Regeneration of an ultrafilter from a two-input tree

Simultaneous acceptance at two complementary second inputs has a closed
witness on a common large support. This recovers the first ultrafilter
without a rank bound on the original well-founded tree.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set
open scoped Classical

variable {p r v : Ultrafilter ℕ}

namespace Tree

def paired (t : Tree (ℕ ⊕ ℕ)) (a y : Bits) : Prop :=
  ∃ z : Bits, t.Cube (Sum.elim a z) (supp y) true ∧
    t.Cube (Sum.elim a (opp z)) (supp y) true

private def readBits (x : Witness) : Bits := fun i => decide (x i = 1)

private theorem join_cont {Z : Type} [TopologicalSpace Z] {a z : Z → Bits}
    (ha : Continuous a) (hz : Continuous z) :
    Continuous (fun x => Sum.elim (a x) (z x)) := by
  apply continuous_pi
  rintro (i | i)
  · exact continuous_pi_iff.mp ha i
  · exact continuous_pi_iff.mp hz i

theorem paired_analytic (t : Tree (ℕ ⊕ ℕ)) : Analytic t.paired := by
  let Y := Bits × Bits × Witness
  let g (y : Y) := readBits y.2.2
  let H (y : Y) := supp y.2.1
  have hg : Continuous g := by
    exact continuous_pi fun i =>
      (show Continuous (fun n : ℕ => decide (n = 1)) from continuous_of_discreteTopology).comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hgo : Continuous (fun y => opp (g y)) :=
    continuous_pi fun i => (show Continuous Bool.not from continuous_of_discreteTopology).comp
      (continuous_pi_iff.mp hg i)
  have hH (i) : IsOpen {y | i ∈ H y} := by
    have h : Continuous (fun y : Y => y.2.1 i) :=
      (continuous_apply i).comp (continuous_fst.comp continuous_snd)
    exact (isOpen_discrete ({true} : Set Bool)).preimage h
  have hf : Continuous (fun y : Y => y.1) := continuous_fst
  refine ⟨_, (t.cube_closed true (join_cont hf hg) hH).inter
    (t.cube_closed true (join_cont hf hgo) hH), ?_⟩
  intro a y
  constructor
  · rintro ⟨z,h₁,h₂⟩
    let x : Witness := fun i => if z i then 1 else 0
    have he : g (a,y,x) = z := by
      funext i
      cases h : z i <;> simp [g, readBits, x, h]
    refine ⟨x, ?_⟩
    change t.Cube (Sum.elim a (g (a,y,x))) (supp y) true ∧
      t.Cube (Sum.elim a (opp (g (a,y,x)))) (supp y) true
    rw [he]
    exact ⟨h₁,h₂⟩
  · rintro ⟨x,h₁,h₂⟩
    exact ⟨g (a,y,x),h₁,h₂⟩

theorem paired_readout (hp : IsSelective p) (t : Tree (ℕ ⊕ ℕ)) (a : Bits) :
    (∃ y, supp y ∈ p ∧ t.paired a y) ↔
      ∃ z : Bits, t.eval p (Sum.elim a z) ∧ t.eval p (Sum.elim a (opp z)) := by
  constructor
  · rintro ⟨y,hy,z,h₁,h₂⟩
    exact ⟨z, ((t.eval_cube hp _ true).mpr ⟨_,hy,h₁⟩).mpr rfl,
      ((t.eval_cube hp _ true).mpr ⟨_,hy,h₂⟩).mpr rfl⟩
  · rintro ⟨z,h₁,h₂⟩
    obtain ⟨H,hH,hc⟩ := (t.eval_cube hp _ true).mp (iff_of_true h₁ rfl)
    obtain ⟨K,hK,hd⟩ := (t.eval_cube hp _ true).mp (iff_of_true h₂ rfl)
    let y : Bits := fun n => decide (n ∈ H ∩ K)
    have he : supp y = H ∩ K := by ext i; simp [supp,y]
    exact ⟨y, he.symm ▸ inter_mem hH hK, z, hc.shrink (he.subset.trans inter_subset_left),
      hd.shrink (he.subset.trans inter_subset_right)⟩

end Tree

/-- Agreement on jointly accepted and jointly rejected pairs suffices when
no vertical section computes the second ultrafilter exactly. -/
theorem regenerate (hp : IsSelective p) (t : Tree (ℕ ⊕ ℕ))
    (hpos : ∀ a z : Bits, supp a ∈ r → supp z ∈ v → t.eval p (Sum.elim a z))
    (hneg : ∀ a z : Bits, supp a ∉ r → supp z ∉ v → ¬ t.eval p (Sum.elim a z))
    (hno : ∀ a : Bits, ¬ ∀ z : Bits, t.eval p (Sum.elim a z) ↔ supp z ∈ v) :
    Represented p r := by
  apply represented hp t.paired_analytic
  intro a
  rw [t.paired_readout hp]
  constructor
  · intro ha
    by_contra hn
    apply hno a
    intro z
    refine ⟨fun ht => ?_,hpos a z ha⟩
    by_contra hz
    exact hn ⟨z,ht,hpos a (opp z) ha (by rwa [supp_opp,Ultrafilter.compl_mem_iff_notMem])⟩
  · rintro ⟨z,h₁,h₂⟩
    by_contra ha
    have hz : supp z ∈ v := by_contra fun hn => hneg a z ha hn h₁
    exact hneg a (opp z) ha (by simp [supp_opp, Ultrafilter.compl_mem_iff_notMem, hz]) h₂

end Idempotent_Ultrafilters.Selective
