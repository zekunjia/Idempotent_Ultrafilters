module

public import Idempotent_Ultrafilters.SampleMenuSearch
public import Idempotent_Ultrafilters.SampleMenuRange

/-! # Exact solutions of the paired choice search -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.MenuTable

open ForcingName Set

variable {M N : Set V}

open Track Menu
open scoped symmDiff

variable {T : MenuTable} {A : V} {s : ℕ → V} {X : Set ℕ} {u : ℕ → ℕ}

def Solution (d : Menu) (B X : Set ℕ) (f g : ℕ → ℕ) : Prop :=
  d.Valid f ∧ d.Valid g ∧ B = d.maskSet f ∆ d.maskSet g ∧ d.Frequent f g X

private theorem diff_iff {f g : ℕ → ℕ} {i : ℕ} :
    i ∈ (T.menu s).maskSet f ∆ (T.menu s).maskSet g ↔
    ¬ (ZFSet.pair (s i) (nat (f i)) ∈ T.mask ↔ ZFSet.pair (s i) (nat (g i)) ∈ T.mask) := by
  simp only [mem_symmDiff,maskSet,mem_ofPred_eq,menu_mask]
  tauto

theorem solved (p : ∀ n, T.Check A n X s u) :
    Solution (T.menu s) {i | s i ∈ A} X (slot u 0) (slot u 1) := by
  have co (i j : ℕ) := (p (i+j+1) i (by omega)).1 j (by omega)
  refine ⟨fun i j => (menu_compat ..).mpr (co i j).1,
    fun i j => (menu_compat ..).mpr (co i j).2,?_,?_⟩
  · ext i
    exact (p (i+1) i (by omega)).2.1.trans diff_iff.symm
  · intro k
    obtain ⟨_,_,ge,mem,_⟩ := p (k + slot u 2 k + 1) k (by omega)
    refine ⟨_,ge,mem (by omega),?_⟩
    intro j hj
    let b := Bases.cell j (slot u 2 k)
    have row := (p (k+b+1) k (by omega)).2.2.2.2 j hj (show b < k+b+1 by omega)
    exact ⟨(menu_row ..).mpr row.1,(menu_row ..).mpr row.2⟩

theorem Solution.check {f g : ℕ → ℕ}
    (q : Solution (T.menu s) {i | s i ∈ A} X f g) : ∃ u, ∀ n, T.Check A n X s u := by
  obtain ⟨vf,vg,e,h⟩ := q
  choose z hz mz row using h
  obtain ⟨u,fu,gu,zu⟩ := pack_slots f g z
  refine ⟨u,?_⟩
  intro n i hi
  have eq := Set.ext_iff.mp e i
  simp only [key,fu,gu,zu]
  refine ⟨fun j _ => ⟨(menu_compat ..).mp (vf i j),(menu_compat ..).mp (vg i j)⟩,
    eq.trans diff_iff,hz i,fun _ => mz i,?_⟩
  intro j hj _
  exact ⟨(menu_row ..).mp (row i j hj).1,(menu_row ..).mp (row i j hj).2⟩

end Idempotent_Ultrafilters.Universe.Sample.MenuTable
