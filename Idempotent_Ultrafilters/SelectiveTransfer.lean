module

public import Idempotent_Ultrafilters.ReservoirFusion
public import Mathlib.Logic.Equiv.List

/-! # Closed projections and selective ultrafilters

A reservoir can exclude an entire analytic family if none of its members
belongs to the ultrafilter. The labels may be countable and need not take
values in a compact space.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set Filter Topology
open scoped Classical

namespace Transfer

variable {p : Ultrafilter ℕ} {A : Set (Set ℕ)} {s : Finset ℕ}

/-- A member of the family extends the given stem inside the reservoir. -/
def Realizes (A : Set (Set ℕ)) (s : Finset ℕ) (H : Set ℕ) :=
  ∃ X ∈ A, (↑s : Set ℕ) ⊆ X ∧ X ⊆ ↑s ∪ H

def Positive (p : Ultrafilter ℕ) (A : Set (Set ℕ)) (s : Finset ℕ) :=
  ∀ H ∈ p, Realizes A s H

theorem Positive.children (hp : IsSelective p) (hi : ∀ X ∈ A, X.Infinite)
    (hs : Positive p A s) : {i | Positive p A (insert i s)} ∈ p := by
  by_contra hn
  have bad (i : ℕ) : ∃ K ∈ p, Realizes A (insert i s) K → Positive p A (insert i s) := by
    by_cases h : Positive p A (insert i s)
    · exact ⟨univ,univ_mem,fun _ => h⟩
    · unfold Positive at h
      push Not at h
      obtain ⟨K,hK,h⟩ := h
      exact ⟨K,hK,fun r => (h r).elim⟩
  choose K hk hK using bad
  obtain ⟨L,hl,hd⟩ := hp.diagonal K hk
  obtain ⟨X,hx,hsx,hsub⟩ := hs _ (inter_mem hl (Ultrafilter.compl_mem_iff_notMem.mpr hn))
  have he := ((hi X hx).sdiff s.finite_toSet).nonempty
  let i := Nat.find he
  have his : i ∈ X \ ↑s := Nat.find_spec he
  have hiL := (hsub his.1).resolve_left his.2
  apply hiL.2
  refine hK i ⟨X,hx,?_,?_⟩
  · rw [Finset.coe_insert]
    exact insert_subset his.1 hsx
  · rw [Finset.coe_insert]
    intro j hj
    by_cases hn : j ∈ insert i (s : Set ℕ)
    · exact Or.inl hn
    have hj' : j ∈ X \ ↑s := ⟨hj,fun h => hn (Or.inr h)⟩
    exact Or.inr (hd _ hiL.1 _ ((hsub hj).resolve_left hj'.2).1
      (lt_of_le_of_ne (Nat.find_min' he hj') (fun e => hn (Or.inl e.symm))))

theorem Positive.reservoir (hp : IsSelective p) (hi : ∀ X ∈ A, X.Infinite)
    (hs : Positive p A s) :
    ∃ H ∈ p, ∀ t : Finset ℕ, (↑t : Set ℕ) ⊆ H → Positive p A (s ∪ t) := by
  let P (t : Finset ℕ) := {i | Positive p A (s ∪ t) → Positive p A (insert i (s ∪ t))}
  have hP (t) : P t ∈ p := by
    by_cases h : Positive p A (s ∪ t)
    · exact mem_of_superset (h.children hp hi) fun _ hn _ => hn
    · exact mem_of_superset univ_mem fun _ _ ht => (h ht).elim
  obtain ⟨H,hH,hd⟩ := hp.all_stems P hP
  refine ⟨_,inter_mem hH (hP ∅),?_⟩
  intro t
  induction t using Finset.induction_on_max with
  | empty => simpa using hs
  | insert a t ha ih =>
    intro h
    have h' : (↑t : Set ℕ) ⊆ H ∩ P ∅ := fun n hn => h (Finset.mem_insert_of_mem hn)
    have he : a ∈ P t := by
      rcases t.eq_empty_or_nonempty with e|ht
      · subst t
        exact (h (Finset.mem_insert_self _ _)).2
      · exact hd _ (h' (t.max'_mem ht)).1 _ (h (Finset.mem_insert_self _ _)).1
          (ha _ (t.max'_mem ht)) t (fun _ hn => t.le_max' _ hn)
    rw [Finset.union_insert]
    exact he (ih h')

def Split (B : ℕ → Set (Set ℕ)) (p : Ultrafilter ℕ) : Demand := fun s H =>
  (∃ n, ∀ t : Finset ℕ, (↑t : Set ℕ) ⊆ H → Positive p (B n) (s ∪ t)) ∨
  (∀ n, ¬Realizes (B n) s H)

/-- The number of selected integers before a label becomes decidable
is not bounded in advance. A diagonal set lets us rule out label number
`n` only at stems which already contain an integer at least `n`. -/
theorem split_dense (hp : IsSelective p) (B : ℕ → Set (Set ℕ))
    (hi : ∀ n, ∀ X ∈ B n, X.Infinite) : Dense p (Split B p) := by
  intro s H hH
  by_cases h : ∃ t : Finset ℕ, (↑t : Set ℕ) ⊆ H ∧ ∃ n, Positive p (B n) (s ∪ t)
  · obtain ⟨t,ht,n,h⟩ := h
    obtain ⟨K,hK,hf⟩ := h.reservoir hp (hi n)
    exact ⟨t,ht,K,hK,Or.inl ⟨n,hf⟩⟩
  have neg (t : Finset ℕ) (n : ℕ) : ∃ K ∈ p, (↑t : Set ℕ) ⊆ H →
      ¬Realizes (B n) (s ∪ t) K := by
    by_cases ht : (↑t : Set ℕ) ⊆ H
    · have hn : ¬Positive p (B n) (s ∪ t) := fun e => h ⟨t,ht,n,e⟩
      unfold Positive at hn
      push Not at hn
      obtain ⟨K,hK,hn⟩ := hn
      exact ⟨K,hK,fun _ => hn⟩
    · exact ⟨univ,univ_mem,fun he => (ht he).elim⟩
  choose K hK he using neg
  let P (t : Finset ℕ) := ⋂ n ∈ Iic (t.sup id), K t n
  have hP (t) : P t ∈ p :=
    (biInter_mem (finite_Iic (t.sup id))).mpr fun n _ => hK t n
  obtain ⟨L,hL,hd⟩ := hp.all_stems P hP
  refine ⟨∅,by simp,L ∩ H,inter_mem hL hH,Or.inr ?_⟩
  rw [Finset.union_empty]
  rintro n ⟨X,hX,hs,hx⟩
  obtain ⟨i,hi',hin⟩ := ((hi n X hX).sdiff s.finite_toSet).exists_gt n
  let t := (Finset.range (i+1)).filter (· ∈ X \ ↑s)
  have ht (m) : m ∈ t ↔ m ≤ i ∧ m ∈ X \ ↑s := by simp [t]
  have hiL := (hx hi'.1).resolve_left hi'.2
  have sub : (↑t : Set ℕ) ⊆ H := by
    intro j hj
    have hh := ((ht j).mp hj).2
    exact ((hx hh.1).resolve_left hh.2).2
  apply he t n sub
  rw [Realizes,Finset.coe_union]
  refine ⟨X,hX,union_subset hs (fun j hj => ((ht j).mp hj).2.1),?_⟩
  intro j hj
  by_cases hjs : j ∈ (↑s : Set ℕ) ∪ ↑t
  · exact Or.inl hjs
  have hj' : j ∈ X \ ↑s := ⟨hj,fun e => hjs (Or.inl e)⟩
  have hij : i < j := lt_of_not_ge fun e => hjs (Or.inr ((ht j).mpr ⟨e,hj'⟩))
  have hjL := (hx hj).resolve_left hj'.2
  have htp := hd i hiL.1 j hjL.1 hij t (fun _ hm => ((ht _).mp hm).1)
  exact Or.inr (mem_iInter₂.mp htp n
    (hin.le.trans (Finset.le_sup (f := id) ((ht i).mpr ⟨le_rfl,hi'⟩))))

def Approximates (X : Set ℕ) (A : Set (Set ℕ)) :=
  ∀ t : Finset ℕ, (↑t : Set ℕ) ⊆ X → ∃ Y ∈ A, (↑t : Set ℕ) ⊆ Y ∧ Y ⊆ X

theorem split_step {B : ℕ → Set (Set ℕ)} {X : Set ℕ} (hx : X ∈ p)
    (h : Hits p (Split B p) X) (ha : Approximates X (⋃ n, B n)) :
    ∃ n, Approximates X (B n) := by
  obtain ⟨s,H,_,hs,hsub,ht⟩ := h
  rcases hs with ⟨n,hn⟩|hn
  · refine ⟨n,fun t htt => ?_⟩
    have he : (↑(t \ s) : Set ℕ) ⊆ H := fun j hj =>
      (ht j (htt (Finset.mem_sdiff.mp hj).1) (Finset.mem_sdiff.mp hj).2).1
    have h' := hn _ he X hx
    rw [Realizes,Finset.coe_union,Finset.coe_sdiff,union_sdiff_self] at h'
    obtain ⟨Y,hy,hu,hY⟩ := h'
    exact ⟨Y,hy,subset_union_right.trans hu,hY.trans (union_subset (union_subset hsub htt)
      (Subset.refl _))⟩
  · obtain ⟨Y,hy,hsy,hyx⟩ := ha s hsub
    obtain ⟨n,hy⟩ := mem_iUnion.mp hy
    exact (hn n ⟨Y,hy,hsy,fun j hj => or_iff_not_imp_left.mpr
      (fun hjs => (ht j (hyx hj) hjs).1)⟩).elim

variable {α : Type*} {C : Set (Bits × (ℕ → α))}

def Projection (C : Set (Bits × (ℕ → α))) (l : List α) : Set (Set ℕ) :=
  {Y | Y.Infinite ∧ ∃ x y, (x,y) ∈ C ∧ supp x = Y ∧ ∀ i (hi : i < l.length), y i = l[i]}

theorem Projection.cover (C : Set (Bits × (ℕ → α))) (l : List α) {e : ℕ → α}
    (he : Function.Surjective e) : Projection C l ⊆ ⋃ n, Projection C (l ++ [e n]) := by
  rintro Y ⟨hY,x,y,hc,hs,hy⟩
  obtain ⟨n,hn⟩ := he (y l.length)
  refine mem_iUnion.mpr ⟨n,hY,x,y,hc,hs,fun i hi => ?_⟩
  by_cases h : i < l.length
  · rw [List.getElem_append_left h]
    exact hy i h
  · simp only [List.length_append,List.length_cons,List.length_nil] at hi
    have eq : i = l.length := by omega
    subst i
    simp [hn]

theorem closed_branch [TopologicalSpace α] (hc : IsClosed C) {X : Set ℕ}
    (h0 : Approximates X (Projection C []))
    (step : ∀ l, Approximates X (Projection C l) →
      ∃ a, Approximates X (Projection C (l ++ [a]))) :
    ∃ x y, (x,y) ∈ C ∧ supp x = X := by
  let S := {l : List α // Approximates X (Projection C l)}
  choose f hf using fun l : S => step l.val l.property
  let R : ℕ → S := Nat.rec ⟨[],h0⟩ (fun _ l => ⟨_,hf l⟩)
  let y (i : ℕ) := f (R i)
  have next (i) : (R (i+1)).val = (R i).val ++ [y i] := rfl
  have len (n) : (R n).val.length = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [next,ih]
  have val (n) : ∀ i (hi : i < (R n).val.length), (R n).val[i] = y i := by
    induction n with
    | zero => simp [len]
    | succ n ih =>
      rw [next]
      intro i hi
      by_cases h : i < (R n).val.length
      · rw [List.getElem_append_left h]
        exact ih i h
      · simp only [List.length_append,List.length_cons,List.length_nil,len] at hi
        rw [len] at h
        have eq : i = n := by omega
        subst i
        rw [List.getElem_append_right (by simp [len])]
        simp [len]
  let x : Bits := fun i => decide (i ∈ X)
  have xeq : supp x = X := by ext; simp [supp,x]
  have approx (n : ℕ) : ∃ w ∈ C, ∀ i < n, x i = w.1 i ∧ y i = w.2 i := by
    let t := (Finset.range n).filter (· ∈ X)
    have ht : (↑t : Set ℕ) ⊆ X := fun _ hi => (Finset.mem_filter.mp hi).2
    obtain ⟨Y,⟨_,a,b,hw,hs,hb⟩,htY,hYX⟩ := (R n).property t ht
    refine ⟨(a,b),hw,fun i hi => ⟨?_,?_⟩⟩
    · have eq : i ∈ X ↔ i ∈ Y := ⟨fun h => htY
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,h⟩),fun h => hYX h⟩
      rw [← xeq,← hs] at eq
      exact Bool.eq_iff_iff.mpr eq
    · have hi' : i < (R n).val.length := (len n).symm ▸ hi
      exact ((hb i hi').trans (val n i hi')).symm
  choose w hw ha using approx
  refine ⟨x,y,hc.mem_of_tendsto (f := w) (b := atTop) ?_ (Eventually.of_forall hw),xeq⟩
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
    (tendsto_pi_nhds.mpr fun i => ?_)
  · exact tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono fun n h => (ha n i h).1)
  · exact tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono fun n h => (ha n i h).2)

end Transfer

open Transfer

/-- If a closed relation with countable labels admits no witness supported on a
member of a selective ultrafilter, one large set rules out all infinite supports
contained in it. This is a simultaneous assertion for every label sequence. -/
theorem IsSelective.transfer {α : Type*} [Countable α] [TopologicalSpace α]
    {p : Ultrafilter ℕ} (hp : IsSelective p) {C : Set (Bits × (ℕ → α))} (hc : IsClosed C)
    (h : ∀ x y, (x,y) ∈ C → supp x ∉ p) :
    ∃ H ∈ p, ∀ x y, (x,y) ∈ C → supp x ⊆ H → (supp x).Finite := by
  by_contra hn
  push Not at hn
  obtain ⟨_,y,_,_,_⟩ := hn univ univ_mem
  have : Nonempty α := ⟨y 0⟩
  obtain ⟨e,he⟩ := exists_surjective_nat α
  obtain ⟨L,hL⟩ := exists_surjective_nat (List α)
  let B (l : List α) (n : ℕ) := Projection C (l ++ [e n])
  have h0 : Positive p (Projection C []) ∅ := by
    intro H hh
    obtain ⟨x,z,hc',hs,hi⟩ := hn H hh
    exact ⟨supp x,⟨hi,x,z,hc',rfl,by simp⟩,by simp,hs.trans subset_union_right⟩
  obtain ⟨K,hK,hf⟩ := Positive.reservoir (A := Projection C []) hp (fun _ hr => hr.1) h0
  obtain ⟨Z,hz,hZ,hits⟩ := meet_countably hp (fun i => Split (B (L i)) p)
    (fun _ => split_dense hp _ (fun _ _ hr => hr.1)) ∅ K hK
  have hsub : Z ⊆ K := fun i hi => (hZ.2 i hi (Finset.notMem_empty i)).1
  have base : Approximates Z (Projection C []) := by
    intro t ht
    have hh := hf t (ht.trans hsub) Z hz
    rw [Finset.empty_union] at hh
    obtain ⟨Y,hy,hty,hsub⟩ := hh
    exact ⟨Y,hy,hty,hsub.trans (union_subset ht (Subset.refl _))⟩
  have advance (l) (ha : Approximates Z (Projection C l)) :
      ∃ a, Approximates Z (Projection C (l ++ [a])) := by
    obtain ⟨i,hi⟩ := hL l
    have hhit := hits i
    rw [hi] at hhit
    have he' : Approximates Z (⋃ n, B l n) := by
      intro t ht
      obtain ⟨Y,hy,hty,hyz⟩ := ha t ht
      exact ⟨Y,Projection.cover C l he hy,hty,hyz⟩
    obtain ⟨n,hn⟩ := split_step hz hhit he'
    exact ⟨e n,hn⟩
  obtain ⟨x,z,hc',hx⟩ := closed_branch hc base advance
  exact h x z hc' (hx.symm ▸ hz)

end Idempotent_Ultrafilters.Selective
