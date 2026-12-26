module

public import Idempotent_Ultrafilters.CompareNames
public import Idempotent_Ultrafilters.CompareReady
public import Idempotent_Ultrafilters.UniverseArrays
public import Idempotent_Ultrafilters.UniverseBinary
public import Idempotent_Ultrafilters.RawPathCode

/-!
# Common realizers for two coded profiles

Only the evaluated rows and the answer bits need codes in the model.
The functions assigning tests to samples need not themselves be coded.
The finite joint condition gives a descending internal sequence, so the
simultaneous realizer can be chosen in the model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set
open Law (Tests Sample Realizes JointFinite testSet)

structure ProfileRows (W : Set V) (F : Tests) (s : Sample) : Prop where
  rows : omegaGraph (fun i => real (testSet F s i)) ∈ W
  answers : {i | s.2 i = true} ∈ reals W

def ListsFilter (F : Tests) (s : Sample) (w : Mixed.Family) :=
  ∀ A ∈ w, ∃ i, testSet F s i = A ∧ s.2 i = true

variable {W : Set V} {F : Tests} {s t : Sample} {X Y : Set ℕ} {w : Mixed.Family}

theorem ListsFilter.pseudo (hw : ListsFilter F s w) (hy : Realizes F s Y) : Pseudo w Y := by
  refine ⟨hy.1,fun A ha => ?_⟩
  obtain ⟨i,rfl,e⟩ := hw A ha
  exact hy.approximates.2 i e

namespace ProfileRows

theorem agrees_def (hs : ProfileRows W F s) (h : TransitiveZF W)
    {k : ℕ} {i n : Env k → ℕ} (hi : Number W i) (hn : Number W n) :
    Definable W fun v => F (i v) s (n v) = s.2 (i v) := by
  have a : RealTerm W (fun _ : Env k => {i | s.2 i = true}) := Term.param hs.answers
  apply ((FilterTest.digit hn (omegaReal h hs.rows hi)).iff (FilterTest.digit hi a)).congr
  intro v _
  change (F (i v) s (n v) = true ↔ s.2 (i v) = true) ↔ _
  cases F (i v) s (n v) <;> cases s.2 (i v) <;> decide

def block (F : Tests) (X : Set ℕ) (s t : Sample) (n : ℕ) :=
  {m ∈ X | ∀ i ≤ n, F i s m = s.2 i ∧ F i t m = t.2 i}

theorem blocks (hs : ProfileRows W F s) (ht : ProfileRows W F t) (h : TransitiveZF W)
    (hx : X ∈ reals W) : omegaGraph (fun n => real (block F X s t n)) ∈ W := by
  have idm : Unary W (fun n => n) := fun a => a
  have e : Endomap W (fun x => real (block F X s t (num x))) := by
    intro k a ha
    apply realAbstraction h (fun v m => m ∈ block F X s t (num (a v)))
    have m := (first W k).num h
    have x : RealTerm W (fun _ : Env (k+1) => X) := Term.param hx
    apply (FilterTest.digit m x).and
    apply allNat h
    have i := (first W (k+1)).num h
    exact (Diagonal.le i (ha.num h).lift.lift).imp
      ((hs.agrees_def h i m.lift).and (ht.agrees_def h i m.lift))
  simpa only [num_nat] using Site.map_omega h (idm.graph_mem h)
    (F := fun x => real (block F X s t (num x))) e

theorem common (hs : ProfileRows W F s) (ht : ProfileRows W F t) (h : TransitiveZF W)
    (hx : X ∈ reals W) (hj : JointFinite F X s t) :
    ∃ Y ∈ reals W, Y ⊆ X ∧ Realizes F s Y ∧ Realizes F t Y := by
  have hi (n : ℕ) : (block F X s t n).Infinite := by
    apply (hj (Finset.range (n+1))).mono
    intro m hm
    exact ⟨hm.1,fun i he => hm.2 i (Finset.mem_range.mpr (Nat.lt_succ_of_le he))⟩
  have hd (n : ℕ) : (block F X s t (n+1) \ block F X s t n).Finite := by
    have sub : block F X s t (n+1) ⊆ block F X s t n :=
      fun _ hm => ⟨hm.1,fun i he => hm.2 i (Nat.le_succ_of_le he)⟩
    rw [sdiff_eq_empty.mpr sub]
    exact finite_empty
  obtain ⟨Z,hz,inf,approx⟩ := diagonal h (hs.blocks ht h hx) hi hd
  have large : (Z ∩ X).Infinite := by
    apply (inf.sdiff (approx 0)).mono
    intro m hm
    exact ⟨hm.1,by_contra fun e => hm.2 ⟨hm.1,fun z => e z.1⟩⟩
  have eventual (i : ℕ) : ∃ k, ∀ m ∈ Z ∩ X, k ≤ m →
      F i s m = s.2 i ∧ F i t m = t.2 i := by
    obtain ⟨k,hk⟩ := (approx i).bddAbove
    refine ⟨k+1,fun m hm he => ?_⟩
    have good : m ∈ block F X s t i := by_contra fun e =>
      (Nat.not_succ_le_self k) (he.trans (hk (show m ∈ _ from ⟨hm.1,e⟩)))
    exact good.2 i le_rfl
  choose k hk using eventual
  exact ⟨_,inter_mem_reals h hz hx,inter_subset_right,
    ⟨large,fun i => ⟨k i,fun m hm he => (hk i m hm he).1⟩⟩,
    ⟨large,fun i => ⟨k i,fun m hm he => (hk i m hm he).2⟩⟩⟩

end ProfileRows

end Idempotent_Ultrafilters.Universe
