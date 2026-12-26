module

public import Idempotent_Ultrafilters.Coherence
public import Idempotent_Ultrafilters.Basic
public import Mathlib.Logic.Equiv.Finset

/-!
# Reading an ultrafilter from coherent arrays

We isolate a meeting hypothesis on the supports of arrays. Totality implies
density of the required sets, not that a given ultrafilter meets them.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Set Filter
open scoped Classical

def Front (R : Family) (X : Set ℕ) (A B D : Mask) : Set (Set ℕ) :=
  {Y | Y ⊆ X ∧ ∃ I, ∃ S : Solution I, R I S ∧ range S.y = Y ∧
      A ∈ range I.test ∧ B ∈ range I.test ∧ D ∈ range I.test}

def Meets (R : Family) (p : Ultrafilter ℕ) : Prop :=
  ∀ X ∈ p, ∀ A B D, ∃ Y ∈ p, Y ∈ Front R X A B D

def Chosen (R : Family) (p : Ultrafilter ℕ) (A : Mask) : Prop :=
  ∃ Y ∈ p, Occurs R A true Y

variable {R : Family} {p : Ultrafilter ℕ} {X Y : Set ℕ} {A B D : Mask}

private def expand (A : Mask) : List (Option Word) → Mask
  | [] => A
  | none :: xs => (expand A xs)ᶜ
  | (some s) :: xs => sec (expand A xs) s

theorem Total.dense (ht : Total R) (A B D : Mask) {Z : Set ℕ} (hz : Z.Infinite)
    (hsub : Z ⊆ X) : ∃ Y ∈ Front R X A B D, Y.Infinite ∧ Y ⊆ Z := by
  let seed := fun b : Bool × Bool => if b.1 then A else if b.2 then B else D
  let f := fun q : (Bool × Bool) × List (Option Word) => expand (seed q.1) q.2
  obtain ⟨t,he⟩ := (countable_range f).exists_eq_range (range_nonempty _)
  have hc (i : ℕ) : ∃ j, t j = (t i)ᶜ := by
    obtain ⟨⟨b,xs⟩,hb⟩ := he.symm.subset (mem_range_self i)
    change (t i)ᶜ ∈ range t
    rw [← he,← hb]
    exact ⟨(b,none :: xs),rfl⟩
  have hs (i : ℕ) (s : Word) : ∃ j, t j = sec (t i) s := by
    obtain ⟨⟨b,xs⟩,hb⟩ := he.symm.subset (mem_range_self i)
    change sec (t i) s ∈ range t
    rw [← he,← hb]
    exact ⟨(b,some s :: xs),rfl⟩
  let I : Instance := ⟨Z,hz,t,hc,hs⟩
  obtain ⟨S,hS⟩ := ht I
  have hy : range S.y ⊆ Z := range_subset_iff.mpr S.inside
  refine ⟨_,⟨hy.trans hsub,I,S,hS,rfl,?_,?_,?_⟩,infinite_range_of_injective S.inc.injective,hy⟩
  · exact he.subset ⟨((true,false),[]),rfl⟩
  · exact he.subset ⟨((false,true),[]),rfl⟩
  · exact he.subset ⟨((false,false),[]),rfl⟩

theorem intersect_infinite (hf : Free p) (hx : X ∈ p) (hy : Y ∈ p) :
    (X ∩ Y).Infinite := by
  intro h
  obtain ⟨n,hn⟩ := h.bddAbove
  obtain ⟨m,hm,hle⟩ := Ultrafilter.nonempty_of_mem
    (inter_mem (inter_mem hx hy) (hf.tail (n+1)))
  exact Nat.not_succ_le_self n (le_trans hle (hn hm))

theorem Coherent.support_bit (h : Coherent R) {U : Set (Set ℕ)}
    (hy : Y ∈ U) (hit : ∀ Z ∈ U, (Y ∩ Z).Infinite)
    {b : Bool} (ho : Occurs R A b Y) : (∃ Z ∈ U, Occurs R A true Z) ↔ b = true := by
  cases b
  · refine ⟨?_,by simp⟩
    rintro ⟨Z,hz,he⟩
    exact False.elim (hit Z hz (h A Y Z ho he))
  · exact iff_of_true ⟨Y,hy,ho⟩ rfl

theorem Coherent.read_bit (h : Coherent R) (hf : Free p) (hy : Y ∈ p)
    {b : Bool} (ho : Occurs R A b Y) : Chosen R p A ↔ b = true :=
  h.support_bit (U := {Z | Z ∈ p}) hy (fun _ hz => intersect_infinite hf hy hz) ho

theorem Solution.adjacent {I : Instance} (S : Solution I) {i n : ℕ} (hi : i ≤ n) :
    S.w n (n+1) ∈ I.test i ↔ S.bit i = true := by
  have ht := S.tests n (n+1) [] (by simp [indices]) i hi
  rw [assemble, signed] at ht
  split at ht
  · exact iff_of_true ht ‹_›
  · exact iff_of_false ht ‹_›

theorem Solution.read_sharp {I : Instance} (S : Solution I) (a : ℕ)
    (P : Mask → Prop) (e : ∀ i, P (I.test i) ↔ S.bit i = true) :
    S.sharp a = {s | P (sec (I.test a) s)} := by
  ext s
  change (∃ j, I.test j = sec (I.test a) s ∧ S.bit j = true) ↔ P (sec (I.test a) s)
  constructor
  · rintro ⟨j,hj,hj'⟩
    rwa [← hj,e]
  · intro hq
    obtain ⟨j,hj⟩ := I.sect a s
    exact ⟨j,hj,(e j).mp (by rw [hj]; exact hq)⟩

theorem Coherent.test_bit (h : Coherent R) (hf : Free p)
    {I : Instance} {S : Solution I} (hs : R I S) (hy : range S.y ∈ p) (i : ℕ) :
    Chosen R p (I.test i) ↔ S.bit i = true :=
  h.read_bit hf hy ⟨I,S,hs,rfl,i,rfl,.inl rfl⟩

theorem Coherent.realize (h : Coherent R) (hf : Free p) (hm : Meets R p)
    (hx : X ∈ p) (A B D : Mask) :
    ∃ s, lo s ∈ X ∧ hi s ∈ X ∧ (s ∈ A ↔ Chosen R p A) ∧
      (s ∈ B ↔ Chosen R p B) ∧ (s ∈ D ↔ Chosen R p D) := by
  obtain ⟨_,hy,hsu,I,S,hs,rfl,⟨a,rfl⟩,⟨b,rfl⟩,⟨d,rfl⟩⟩ := hm X hx A B D
  let n := a + b + d
  have ha (i : ℕ) (hi : i ≤ n) : S.w n (n+1) ∈ I.test i ↔ Chosen R p (I.test i) := by
    exact (S.adjacent hi).trans (h.test_bit hf hs hy i).symm
  refine ⟨_,?_,?_,ha a (by unfold n; omega),ha b (by unfold n; omega),ha d (by unfold n; omega)⟩
  · rw [(S.ends n (n+1) (Nat.lt_succ_self n)).1]
    exact hsu (mem_range_self n)
  · rw [(S.ends n (n+1) (Nat.lt_succ_self n)).2]
    exact hsu (mem_range_self (n+1))

theorem Coherent.read (h : Coherent R) (hf : Free p) (hm : Meets R p) :
    ∃ q : Ultrafilter Word, (∀ A : Mask, A ∈ q ↔ Chosen R p A) ∧
      q.map lo = p ∧ q.map hi = p ∧ ∀ A : Mask, A ∈ q ↔ {s | sec A s ∈ q} ∈ q := by
  have rep := h.realize hf hm (univ_mem : (univ : Set ℕ) ∈ p)
  let f : Filter Word :=
    { sets := {A | Chosen R p A}
      univ_sets := by
        obtain ⟨_,_,_,ha,_⟩ := rep univ univ univ
        exact ha.mp (mem_univ _)
      sets_of_superset := by
        intro A B ha hab
        obtain ⟨_,_,_,ea,eb,_⟩ := rep A B B
        exact eb.mp (hab (ea.mpr ha))
      inter_sets := by
        intro A B ha hb
        obtain ⟨_,_,_,ea,eb,ec⟩ := rep A B (A ∩ B)
        exact ec.mp ⟨ea.mpr ha,eb.mpr hb⟩ }
  have hc (A : Mask) : Aᶜ ∉ f ↔ A ∈ f := by
    obtain ⟨s,_,_,ea,eb,_⟩ := rep A Aᶜ A
    change ¬ Chosen R p Aᶜ ↔ Chosen R p A
    rw [← ea,← eb]
    exact not_not
  let q := Ultrafilter.ofComplNotMemIff f hc
  have eq (A : Mask) : A ∈ q ↔ Chosen R p A := Iff.rfl
  refine ⟨q,eq,?_,?_,?_⟩
  · apply Ultrafilter.coe_le_coe.mp
    intro C hc'
    obtain ⟨_,hlo,_,ha,_⟩ := h.realize hf hm hc' (mn C) ∅ ∅
    exact ha.mp hlo
  · apply Ultrafilter.coe_le_coe.mp
    intro C hc'
    obtain ⟨_,_,hhi,ha,_⟩ := h.realize hf hm hc' (mx C) ∅ ∅
    exact ha.mp hhi
  · intro A
    obtain ⟨_,hy,_,I,S,hs,rfl,⟨a,rfl⟩,_⟩ := hm univ univ_mem A A A
    have he := S.read_sharp a (fun A => A ∈ q) (fun j => (eq _).trans (h.test_bit hf hs hy j))
    rw [← he,eq,eq,h.test_bit hf hs hy]
    exact (h.read_bit hf hy ⟨I,S,hs,rfl,a,rfl,.inr rfl⟩).symm

end Idempotent_Ultrafilters.Words
