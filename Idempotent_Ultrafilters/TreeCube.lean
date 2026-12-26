module

public import Idempotent_Ultrafilters.Selective

/-!
# Substitution and homogeneous branches of arbitrary limit trees

Restricting paths to increasing sequences in a given support is defined
recursively. Having all such terminal tests equal to a given bit is a
closed condition in the input and the support.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set

variable {I J : Type} {p : Ultrafilter ℕ}

/-- Substitute a continuous map at all leaves, leaving the branching unchanged. -/
def Tree.pull (t : Tree I) (f : (J → Bool) → (I → Bool)) (hc : Continuous f) : Tree J :=
  match t with
  | .leaf g hg => .leaf (g ∘ f) (hg.comp hc)
  | .node u => .node fun n => (u n).pull f hc

theorem Tree.eval_pull (p : Ultrafilter ℕ) (t : Tree I)
    (f : (J → Bool) → (I → Bool)) (hc : Continuous f) (x : J → Bool) :
    (t.pull f hc).eval p x ↔ t.eval p (f x) := by
  induction t with
  | leaf g hg => exact Iff.rfl
  | node u ih => simp only [pull, eval, ih]

theorem Tree.Mono.pull {t : Tree I} (ht : t.Mono)
    {f : (J → Bool) → (I → Bool)} (hc : Continuous f) (hm : Monotone f) :
    (t.pull f hc).Mono := by
  induction t with
  | leaf g hg => exact Monotone.comp ht hm
  | node u ih => exact fun n => ih n (ht n)

/-- Every leaf reachable by an increasing path through the support has bit e. -/
def Tree.Cube : Tree I → (I → Bool) → Set ℕ → Bool → Prop
  | .leaf g _, x, _, e => g x = e
  | .node u, x, H, e => ∀ n ∈ H, (u n).Cube x (H ∩ Ioi n) e

theorem Tree.Cube.shrink {t : Tree I} {x : I → Bool} {H K : Set ℕ} {e : Bool}
    (h : t.Cube x H e) (hsub : K ⊆ H) : t.Cube x K e := by
  induction t generalizing H K with
  | leaf g hg => exact h
  | node u ih => exact fun n hn => ih n (h n (hsub hn)) (inter_subset_inter_left _ hsub)

/-- Simultaneous homogenization of all terminal evaluations, by recursively
diagonalizing the child supports. -/
theorem Tree.eval_cube (hp : IsSelective p) (t : Tree I) (x : I → Bool) (e : Bool) :
    (t.eval p x ↔ e = true) ↔ ∃ H ∈ p, t.Cube x H e := by
  induction t with
  | leaf g hg =>
    change (g x = true ↔ e = true) ↔ ∃ H ∈ p, g x = e
    exact ⟨fun h => ⟨univ, univ_mem, Bool.eq_iff_iff.mpr h⟩,
      fun ⟨_,_,h⟩ => Bool.eq_iff_iff.mp h⟩
  | node u ih =>
    let A := {n | (u n).eval p x ↔ e = true}
    have ha : ((Tree.node u).eval p x ↔ e = true) ↔ A ∈ p := by
      cases e
      · have eq : A = {n | (u n).eval p x}ᶜ := by
          ext n
          simp [A]
        rw [eq, Ultrafilter.compl_mem_iff_notMem]
        simp [eval]
      · simp [A,eval]
    rw [ha]
    constructor
    · intro hA
      have aux (n) : ∃ H ∈ p, n ∈ A → (u n).Cube x H e := by
        by_cases hn : n ∈ A
        · obtain ⟨H,hH,hh⟩ := (ih n).mp hn
          exact ⟨H,hH,fun _ => hh⟩
        · exact ⟨univ,univ_mem,fun h => (hn h).elim⟩
      choose H hH hh using aux
      obtain ⟨K,hK,hk⟩ := hp.diagonal H hH
      refine ⟨_,inter_mem hK hA,?_⟩
      intro n hn
      exact (hh n hn.2).shrink fun i hi => hk n hn.1 i hi.1.1 hi.2
    · rintro ⟨H,hH,hh⟩
      exact mem_of_superset hH fun n hn =>
        (ih n).mpr ⟨_, inter_mem hH (hp.1.tail (n+1)), hh n hn⟩

/-- It suffices that membership of each individual support element be open. -/
theorem Tree.cube_closed {Z : Type} [TopologicalSpace Z] (t : Tree I) (e : Bool)
    {f : Z → I → Bool} (hf : Continuous f) {H : Z → Set ℕ}
    (hH : ∀ i, IsOpen {z | i ∈ H z}) :
    IsClosed {z | t.Cube (f z) (H z) e} := by
  induction t generalizing H with
  | leaf g hg => exact isClosed_eq (hg.comp hf) continuous_const
  | node u ih =>
    have eq : {z | (Tree.node u).Cube (f z) (H z) e} =
        ⋂ n, ({z | n ∈ H z}ᶜ ∪ {z | (u n).Cube (f z) (H z ∩ Ioi n) e}) := by
      ext z
      simp only [Cube, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      simp [imp_iff_not_or]
    rw [eq]
    refine isClosed_iInter fun n => (hH n).isClosed_compl.union
      (ih n (H := fun z => H z ∩ Ioi n) ?_)
    intro i
    by_cases h : n < i
    · simpa only [mem_inter_iff, mem_Ioi, h, and_true] using hH i
    · simp [h]

end Idempotent_Ultrafilters.Selective
