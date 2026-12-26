module

public import Idempotent_Ultrafilters.Selective
public import Idempotent_Ultrafilters.LeastBasis

/-!
# A selective ultrafilter meeting a prescribed family of dense requirements

Under a well-order of the reals with countable proper initial segments,
build a tower of infinite subsets of a fixed infinite set. At each stage
one real indexes a dense requirement and also codes a pair colouring.
The requirements need not be closed under taking subsets: we retain the
original witness even when we pass to a smaller homogeneous set.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set Filter
open scoped Classical

namespace Fusion

private def Chain (S : Set (Set ℕ)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, (A \ B).Finite ∨ (B \ A).Finite

private theorem inter_small {A B X Y : Set ℕ} (ha : (A \ X).Finite)
    (hb : (B \ Y).Finite) (h : (A \ B).Finite) : (A \ (X ∩ Y)).Finite := by
  apply ((ha.union hb).union h).subset
  intro n hn
  simp only [mem_union, Set.mem_sdiff, mem_inter_iff] at *
  tauto

/-- A chain modulo finite sets generates a free filter. -/
private theorem extend {S : Set (Set ℕ)} (hs : S.Nonempty)
    (hi : ∀ A ∈ S, A.Infinite) (hc : Chain S) :
    ∃ p : Ultrafilter ℕ, Free p ∧ ∀ A ∈ S, A ∈ p := by
  obtain ⟨A,hA⟩ := hs
  let f : Filter ℕ :=
    { sets := {X | ∃ B ∈ S, (B \ X).Finite}
      univ_sets := ⟨A,hA,by simp⟩
      sets_of_superset := by
        rintro X Y ⟨B,hB,h⟩ hsub
        exact ⟨B,hB,h.subset fun i hi => ⟨hi.1,fun hx => hi.2 (hsub hx)⟩⟩
      inter_sets := by
        rintro X Y ⟨B,hB,h⟩ ⟨C,hC,h'⟩
        rcases hc B hB C hC with e | e
        · exact ⟨B,hB,inter_small h h' e⟩
        · exact ⟨C,hC,by rw [inter_comm]; exact inter_small h' h e⟩ }
  have : NeBot f := by
    rw [neBot_iff, Ne, ← empty_mem_iff_bot]
    rintro ⟨B,hB,h⟩
    exact hi B hB (by simpa using h)
  obtain ⟨p,hp⟩ := Ultrafilter.exists_le f
  refine ⟨p, ?_, fun X hX => hp (show X ∈ f from ⟨X,hX,by simp⟩)⟩
  intro n
  apply Ultrafilter.compl_mem_iff_notMem.mp
  apply hp
  exact ⟨A,hA,(finite_singleton n).subset fun i hi => not_not.mp hi.2⟩

/-- Countable fusion, choosing one point above each successively larger
bound while satisfying the first finitely many constraints. -/
private theorem lower {S : Set (Set ℕ)} (hs : S.Nonempty) (hcount : S.Countable)
    (hi : ∀ A ∈ S, A.Infinite) (hc : Chain S) {D : Set ℕ} (hD : D ∈ S) :
    ∃ X : Set ℕ, X.Infinite ∧ X ⊆ D ∧ ∀ A ∈ S, (X \ A).Finite := by
  obtain ⟨p,hp,hm⟩ := extend hs hi hc
  obtain ⟨f,hf⟩ := hcount.exists_eq_range hs
  have pick (n : ℕ) : ∃ m ∈ D, n < m ∧ ∀ i ∈ Finset.range n, m ∈ f i := by
    have h : ∀ᶠ m in p, ∀ i ∈ Finset.range n, m ∈ f i :=
      (eventually_all_finset _).mpr fun i _ => hm _ (hf.symm ▸ mem_range_self i)
    exact Ultrafilter.nonempty_of_mem (inter_mem (hm _ hD) (inter_mem (hp.tail (n+1)) h))
  choose g hg hn hh using pick
  refine ⟨range g, ?_, range_subset_iff.mpr hg, ?_⟩
  · intro h
    obtain ⟨n,hb⟩ := h.bddAbove
    exact (hn n).not_ge (hb (mem_range_self n))
  · intro B hB
    rw [hf] at hB
    obtain ⟨i,rfl⟩ := hB
    apply ((finite_Iic i).image g).subset
    rintro _ ⟨⟨j,rfl⟩,hj⟩
    exact ⟨j,le_of_not_gt fun h => hj (hh j i (Finset.mem_range.mpr h)),rfl⟩

/-- Ramsey thinning for ordered pairs. First decide each row in a free
ultrafilter, then choose an increasing sequence inside the common colour. -/
private theorem ramsey {X : Set ℕ} (hx : X.Infinite) (c : ℕ → ℕ → Prop) :
    ∃ Y : Set ℕ, Y.Infinite ∧ Y ⊆ X ∧
      ∃ b : Prop, ∀ i ∈ Y, ∀ j ∈ Y, i < j → (c i j ↔ b) := by
  obtain ⟨p,hp,hm⟩ := extend (singleton_nonempty X)
    (by rintro _ rfl; exact hx) (by rintro _ rfl _ rfl; simp)
  let C := {i | {j | c i j} ∈ p}
  have dec : ∃ b : Prop, {i | {j | c i j ↔ b} ∈ p} ∈ p := by
    by_cases h : C ∈ p
    · exact ⟨True, by simpa [C] using h⟩
    · refine ⟨False, ?_⟩
      apply mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr h)
      intro i hi
      simpa only [iff_false] using!
        (Ultrafilter.compl_mem_iff_notMem.mpr (show {j | c i j} ∉ p from hi))
  obtain ⟨b,hb⟩ := dec
  let A := X ∩ {i | {j | c i j ↔ b} ∈ p}
  have hA : A ∈ p := inter_mem (hm X rfl) hb
  have pick (n : ℕ) : ∃ m ∈ A, n < m ∧ ∀ i ≤ n, i ∈ A → (c i m ↔ b) := by
    have h : ∀ᶠ m in p, ∀ i ∈ Finset.range (n+1), i ∈ A → (c i m ↔ b) := by
      refine (eventually_all_finset _).mpr fun i _ => ?_
      by_cases hi : i ∈ A
      · exact mem_of_superset hi.2 fun _ h' _ => h'
      · exact Eventually.of_forall fun _ hi' => (hi hi').elim
    obtain ⟨m,hm',hn,hc⟩ :=
      Ultrafilter.nonempty_of_mem (inter_mem hA (inter_mem (hp.tail (n+1)) h))
    exact ⟨m,hm',hn,fun i hi => hc i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  choose next hnext hgt hcol using pick
  let f : ℕ → ℕ := Nat.rec (next 0) (fun _ m => next m)
  have hinc : StrictMono f := strictMono_nat_of_lt_succ fun i => hgt (f i)
  have hmem (i) : f i ∈ A := by
    cases i with
    | zero => exact hnext 0
    | succ i => exact hnext (f i)
  refine ⟨range f,infinite_range_of_injective hinc.injective,
    range_subset_iff.mpr (fun i => (hmem i).1),b,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
  have hlt := hinc.lt_iff_lt.mp hij
  cases j with
  | zero => exact (Nat.not_lt_zero _ hlt).elim
  | succ j => exact hcol (f j) (f i) (hinc.monotone (Nat.le_of_lt_succ hlt)) (hmem i)

private def stage (D : Set ℕ) (P : Set ℕ → Set (Set ℕ)) (A X : Set ℕ) : Prop :=
  X.Infinite ∧ X ⊆ D ∧ (∃ Y ∈ P A, X ⊆ Y) ∧
    ∃ b : Prop, ∀ i ∈ X, ∀ j ∈ X, i < j → (Nat.pair i j ∈ A ↔ b)

variable {R : Bases.OrderRel}

private theorem tower (h : Bases.Short R) (P : Set ℕ → Set (Set ℕ))
    (hd : ∀ A X : Set ℕ, X.Infinite → ∃ Y ∈ P A, Y.Infinite ∧ Y ⊆ X)
    (D : Set ℕ) (hD : D.Infinite) :
    ∃ f : Set ℕ → Set ℕ, ∀ A, stage D P A (f A) ∧ ∀ B, R B A → (f A \ f B).Finite := by
  let Q (A : Set ℕ) (g : ∀ B, R B A → Set ℕ) (X : Set ℕ) :=
    stage D P A X ∧ ∀ B (e : R B A), (X \ g B e).Finite
  let next (A : Set ℕ) (g : ∀ B, R B A → Set ℕ) :=
    if e : ∃ X, Q A g X then Classical.choose e else ∅
  let f := h.wf.fix (C := fun _ => Set ℕ) next
  refine ⟨f, ?_⟩
  intro A
  induction A using h.wf.induction with
  | h A ih =>
    let S := insert D (f '' {B | R B A})
    have hs : S.Countable := ((h.small A).image f).insert D
    have hi (X) (hx : X ∈ S) : X.Infinite := by
      rcases hx with rfl | ⟨B,hB,rfl⟩
      · exact hD
      · exact (ih B hB).1.1
    have hc : Chain S := by
      rintro X (rfl | ⟨B,hB,rfl⟩) Y (rfl | ⟨C,hC,rfl⟩)
      · simp
      · exact .inr (by rw [sdiff_eq_empty.mpr (ih C hC).1.2.1]; exact finite_empty)
      · exact .inl (by rw [sdiff_eq_empty.mpr (ih B hB).1.2.1]; exact finite_empty)
      · rcases h.trich B C with e | rfl | e
        · exact .inr ((ih C hC).2 B e)
        · simp
        · exact .inl ((ih B hB).2 C e)
    obtain ⟨Z,hZ,hZD,hbelow⟩ := lower (insert_nonempty _ _) hs hi hc (mem_insert _ _)
    obtain ⟨Y,hYP,hY,hYZ⟩ := hd A Z hZ
    obtain ⟨X,hX,hXY,b,hb⟩ := ramsey hY (fun i j => Nat.pair i j ∈ A)
    have hex : ∃ X, Q A (fun B _ => f B) X := by
      refine ⟨X,⟨hX,hXY.trans (hYZ.trans hZD),⟨Y,hYP,hXY⟩,b,hb⟩,?_⟩
      intro B e
      exact (hbelow (f B) (.inr ⟨B,e,rfl⟩)).subset fun i hi => ⟨hYZ (hXY hi.1),hi.2⟩
    have eq : f A = next A (fun B _ => f B) := h.wf.fix_eq next A
    rw [eq]
    unfold next
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex

end Fusion

open Fusion

/-- Meet one dense family per real and select a homogeneous member for every
two-colouring of pairs, while remaining concentrated on the prescribed set. -/
theorem meet_dense {R : Bases.OrderRel} (h : Bases.Short R) (P : Set ℕ → Set (Set ℕ))
    (hd : ∀ A X : Set ℕ, X.Infinite → ∃ Y ∈ P A, Y.Infinite ∧ Y ⊆ X)
    (D : Set ℕ) (hD : D.Infinite) :
    ∃ p : Ultrafilter ℕ, IsSelective p ∧ D ∈ p ∧ ∀ A, ∃ Y ∈ p, Y ∈ P A := by
  obtain ⟨f,hf⟩ := tower h P hd D hD
  have hi : ∀ X ∈ range f, X.Infinite := by
    rintro _ ⟨A,rfl⟩
    exact (hf A).1.1
  have hc : Chain (range f) := by
    rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩
    rcases h.trich A B with e | rfl | e
    · exact .inr ((hf B).2 A e)
    · simp
    · exact .inl ((hf A).2 B e)
  obtain ⟨p,hp,hm⟩ := extend (range_nonempty _) hi hc
  have hmem (A) := hm (f A) (mem_range_self A)
  refine ⟨p,⟨hp,?_⟩,mem_of_superset (hmem D) (hf D).1.2.1,?_⟩
  · intro c
    let A := {n : ℕ | c n.unpair.1 n.unpair.2}
    obtain ⟨b,hb⟩ := (hf A).1.2.2.2
    refine ⟨f A,hmem A,b,?_⟩
    simpa only [A, mem_ofPred_eq, Nat.unpair_pair] using hb
  · intro A
    obtain ⟨Y,hY,hsub⟩ := (hf A).1.2.2.1
    exact ⟨Y,mem_of_superset (hmem A) hsub,hY⟩

end Idempotent_Ultrafilters.Selective
