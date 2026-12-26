module

public import Idempotent_Ultrafilters.Front
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Lemmas

/-! # Dense sets for finite stems and selective reservoirs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set
open scoped Classical

variable {p : Ultrafilter ℕ}

theorem IsSelective.all_stems (hp : IsSelective p)
    (A : Finset ℕ → Set ℕ) (ha : ∀ s, A s ∈ p) :
    ∃ H ∈ p, ∀ i ∈ H, ∀ j ∈ H, i < j → ∀ s : Finset ℕ, (∀ n ∈ s, n ≤ i) → j ∈ A s := by
  let T (i : ℕ) := {j | ∀ s ∈ (Finset.range (i+1)).powerset, j ∈ A s}
  obtain ⟨H,hh,ht⟩ := hp.diagonal T (fun _ => (eventually_all_finset _).mpr fun s _ => ha s)
  exact ⟨H,hh,fun i hi j hj he s hs => ht i hi j hj he s
    (Finset.mem_powerset.mpr fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (hs n hn)))⟩

abbrev Demand := Finset ℕ → Set ℕ → Prop

def Dense (p : Ultrafilter ℕ) (Δ : Demand) :=
  ∀ (s : Finset ℕ) H, H ∈ p → ∃ t : Finset ℕ, (↑t : Set ℕ) ⊆ H ∧
    ∃ K ∈ p, Δ (s ∪ t) K

def Follows (X : Set ℕ) (s : Finset ℕ) (H : Set ℕ) :=
  (s : Set ℕ) ⊆ X ∧ ∀ j ∈ X, j ∉ s → j ∈ H ∧ ∀ i ∈ s, i < j

def Hits (p : Ultrafilter ℕ) (Δ : Demand) (X : Set ℕ) :=
  ∃ s H, H ∈ p ∧ Δ s H ∧ Follows X s H

def Good (p : Ultrafilter ℕ) (Δ : Demand) (s : Finset ℕ) :=
  ∃ L ∈ p, ∀ X : Set ℕ, X.Infinite → X ⊆ L → Hits p Δ (↑s ∪ X)

variable {Δ : Demand} {s : Finset ℕ}

theorem Good.of_hit (hp : Free p) (h : ∃ H ∈ p, Δ s H) : Good p Δ s := by
  obtain ⟨H,hh,he⟩ := h
  refine ⟨_,inter_mem hh (hp.tail (s.sup id + 1)),fun X _ hX =>
    ⟨s,H,hh,he,subset_union_left,?_⟩⟩
  intro j hj hn
  have hx := hX (hj.resolve_left hn)
  exact ⟨hx.1,fun i hi => lt_of_le_of_lt (Finset.le_sup (f := id) hi)
    (show s.sup id < j from hx.2)⟩

theorem Good.of_children (hp : IsSelective p)
    (h : {i | Good p Δ (insert i s)} ∈ p) : Good p Δ s := by
  have aux (i : ℕ) : ∃ L ∈ p, Good p Δ (insert i s) →
      ∀ X : Set ℕ, X.Infinite → X ⊆ L → Hits p Δ (↑(insert i s) ∪ X) := by
    by_cases h' : Good p Δ (insert i s)
    · obtain ⟨L,hl,he⟩ := h'
      exact ⟨L,hl,fun _ => he⟩
    · exact ⟨univ,univ_mem,fun hi => (h' hi).elim⟩
  choose L hl he using aux
  obtain ⟨H,hh,hH⟩ := hp.diagonal L hl
  refine ⟨_,inter_mem hh h,fun X hi hx => ?_⟩
  let i := Nat.find hi.nonempty
  have hx' : i ∈ X := Nat.find_spec hi.nonempty
  have hsub : X \ {i} ⊆ L i := by
    rintro j ⟨hj,hn⟩
    exact hH i (hx hx').1 j (hx hj).1
      (lt_of_le_of_ne (Nat.find_min' hi.nonempty hj) (Ne.symm hn))
  have e := he i (hx hx').2 _ (hi.sdiff (finite_singleton i)) hsub
  have eq : (↑(insert i s) : Set ℕ) ∪ (X \ {i}) = ↑s ∪ X := by
    ext n
    by_cases hn : n = i
    · simp [hn,hx']
    · simp [hn]
  rwa [eq] at e

theorem Dense.good (h : Dense p Δ) (hp : IsSelective p) (s : Finset ℕ) :
    Good p Δ s := by
  let F := {t : Finset ℕ | ∃ K ∈ p, Δ (s ∪ t) K}
  have hit (H) (hh : H ∈ p) : ∃ t ∈ F, (t : Set ℕ) ⊆ H := by
    obtain ⟨t,ht,hk⟩ := h s H hh
    exact ⟨t,hk,ht⟩
  have step (t : Finset ℕ) (_ : t ∉ F)
      (ht : {n | Good p Δ (s ∪ insert n t)} ∈ p) : Good p Δ (s ∪ t) := by
    apply Good.of_children hp
    simpa only [Finset.union_insert] using ht
  simpa using hp.barrier_induction F hit (fun t => Good p Δ (s ∪ t))
    (fun _ ht => Good.of_hit hp.1 ht) step

/-- Every infinite set almost contained in a single large reservoir
meets the specified dense requirement. -/
theorem Dense.reservoir (h : Dense p Δ) (hp : IsSelective p) :
    ∃ L ∈ p, ∀ X : Set ℕ, X.Infinite → (X \ L).Finite → Hits p Δ X := by
  choose A ha hA using fun s => h.good hp s
  obtain ⟨L,hl,he⟩ := hp.all_stems A ha
  refine ⟨L,hl,fun X hX hx => ?_⟩
  obtain ⟨k,hk⟩ := hx.bddAbove
  obtain ⟨i,hi,hik⟩ := hX.exists_gt k
  have hm (j) (hj : j ∈ X) (hij : i ≤ j) : j ∈ L :=
    by_contra fun hn => (hik.trans_le hij).not_ge (hk ⟨hj,hn⟩)
  let t := (Finset.range (i+1)).filter (· ∈ X)
  have ht (m) : m ∈ t ↔ m ≤ i ∧ m ∈ X := by simp [t]
  have sub : X \ ↑t ⊆ A t := by
    rintro j ⟨hj,hn⟩
    have hgt : i < j := lt_of_not_ge fun hij => hn ((ht j).mpr ⟨hij,hj⟩)
    exact he i (hm i hi le_rfl) j (hm _ hj hgt.le) hgt t (fun n hn => ((ht n).mp hn).1)
  have e := hA t _ (hX.sdiff t.finite_toSet) sub
  have hsub : (t : Set ℕ) ⊆ X := fun m h' => ((ht m).mp h').2
  rwa [union_sdiff_self,union_eq_self_of_subset_left hsub] at e

theorem IsSelective.almost_all (hp : IsSelective p) (A : ℕ → Set ℕ) (ha : ∀ i, A i ∈ p) :
    ∃ H ∈ p, ∀ n, (H \ A n).Finite := by
  obtain ⟨H,hh,he⟩ := hp.diagonal (fun i => ⋂ j ∈ Iic i, A j)
    (fun i => (biInter_mem (finite_Iic i)).mpr (fun j _ => ha j))
  refine ⟨H,hh,fun n => ?_⟩
  obtain ⟨i,hi,hn⟩ := Ultrafilter.nonempty_of_mem (inter_mem hh (hp.1.tail n))
  apply (finite_Iic i).subset
  rintro j ⟨hj,hj'⟩
  exact le_of_not_gt fun hij => hj' (mem_iInter₂.mp (he i hi j hj hij) n hn)

theorem meet_countably (hp : IsSelective p) (δ : ℕ → Demand) (hd : ∀ i, Dense p (δ i))
    (s : Finset ℕ) (H : Set ℕ) (hh : H ∈ p) :
    ∃ X ∈ p, Follows X s H ∧ ∀ n, Hits p (δ n) X := by
  choose A ha he using fun i => (hd i).reservoir hp
  obtain ⟨L,hl,hL⟩ := hp.almost_all A ha
  let B := L ∩ (H ∩ {i | s.sup id + 1 ≤ i})
  let X := (s : Set ℕ) ∪ B
  have hb : B ∈ p := inter_mem hl (inter_mem hh (hp.1.tail _))
  have hx : X ∈ p := mem_of_superset hb subset_union_right
  have hi : X.Infinite := by
    intro h
    obtain ⟨k,hk⟩ := h.bddAbove
    obtain ⟨i,hi,hgt⟩ := Ultrafilter.nonempty_of_mem (inter_mem hx (hp.1.tail (k+1)))
    exact Nat.not_succ_le_self k (le_trans hgt (hk hi))
  refine ⟨X,hx,⟨subset_union_left,?_⟩,fun n => he n X hi ?_⟩
  · intro j hj hn
    have h' : j ∈ B := hj.resolve_left hn
    exact ⟨h'.2.1,fun i hi => lt_of_le_of_lt (Finset.le_sup (f := id) hi)
      (show s.sup id < j from h'.2.2)⟩
  · apply (s.finite_toSet.union (hL n)).subset
    rintro m ⟨hm,hn⟩
    exact hm.imp_right (fun h => ⟨h.1,hn⟩)

end Idempotent_Ultrafilters.Selective
