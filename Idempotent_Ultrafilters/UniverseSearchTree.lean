module

public import Idempotent_Ultrafilters.RamseyGeneric
public import Idempotent_Ultrafilters.UniverseCompress
public import Mathlib.Order.WellFounded

/-!
# Numerical search trees

The binary support of a node is interpreted as a finite table. Its first
row records the length and its subsequent rows record the successive
values. The decoder is total; only the rows below the indicated length
matter, and uniqueness of the encoding is not needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Track

open ForcingName

variable {M : Set V}

def table (c : ℕ) := {i | c.testBit i = true}

noncomputable def size (c : ℕ) : ℕ := Recovery.decode (table c) 0

noncomputable def entry (c i : ℕ) : ℕ := Recovery.decode (table c) (i+1)

def extendsByOne (i j : ℕ) : Prop :=
  size i = size j + 1 ∧ ∀ k < size j, entry i k = entry j k

private theorem table_term (h : TransitiveZF M) {k : ℕ} {c : Env k → ℕ} (hc : Number M c) :
    RealTerm M fun v => table (c v) :=
  realAbstraction h (fun v i => (c v).testBit i = true)
    (bit_def h hc.lift ((first M k).num h))

theorem size_def (h : TransitiveZF M) : Unary M size := by
  intro k c hc
  exact Recovery.decode_term h (table_term h hc) (i := fun _ => 0) (Term.param (nat_mem_model h 0))

theorem entry_def (h : TransitiveZF M) : Binary M entry := by
  intro k c i hc hi
  exact Recovery.decode_term h (table_term h hc) (Number.succ hi h)

theorem extendsByOne_def (h : TransitiveZF M) : Diagonal.BinaryTest M extendsByOne := by
  intro k i j hi hj
  have len := size_def h hj
  apply (((size_def h hi).eq (Number.succ len h)).congr
    (Q := fun v => size (i v) = size (j v) + 1) fun _ _ => nat_inj.eq_iff).and
  apply allNat h
  have a := (first M k).num h
  exact ((a.mem len.lift).congr fun _ _ => nat_mem).imp
    (((entry_def h hi.lift a).eq (entry_def h hj.lift a)).congr fun _ _ => nat_inj.eq_iff)

/-- Every prescribed prefix can be realized by a node. -/
theorem node_exists (s : ℕ → ℕ) (n : ℕ) :
    ∃ c : ℕ, size c = n ∧ ∀ i < n, entry c i = s i := by
  let f (i : ℕ) := Nat.casesOn (motive := fun _ => ℕ) i n s
  let F := (Finset.range (n+1)).image fun i => Bases.cell i (f i)
  let c : ℕ := ∑ j ∈ F, 2 ^ j
  have exactRow (i : ℕ) (hi : i ≤ n) (a : ℕ) : Bases.cell i a ∈ table c ↔ f i = a := by
    change (∑ j ∈ F, 2 ^ j : ℕ).testBit (Bases.cell i a) = true ↔ _
    rw [← Nat.mem_bitIndices,← List.mem_toFinset,Finset.toFinset_bitIndices_sum_two_pow]
    constructor
    · intro he
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp he
      obtain ⟨rfl,e⟩ := Bases.cell_injective eq
      exact e
    · rintro rfl
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have read (i : ℕ) (hi : i ≤ n) : Recovery.decode (table c) i = f i := by
    open Classical in
    rcases Nat.find_spec (Recovery.total (table c) i) with e|e
    · exact ((exactRow i hi _).mp e).symm
    · exact (e _ ((exactRow i hi _).mpr rfl)).elim
  exact ⟨c,read 0 (Nat.zero_le n),fun i hi => read (i+1) hi⟩

/-- An infinite descending chain is equivalent to a simultaneous witness
for all levels of a hereditary test depending only on prefixes. -/
theorem search_iff {Q : ℕ → (ℕ → ℕ) → Prop}
    (loc : ∀ n s t, (∀ i < n, s i = t i) → (Q n s ↔ Q n t))
    (down : ∀ n m s, n ≤ m → Q m s → Q n s) :
    (¬ WellFounded (fun i j => extendsByOne i j ∧ Q (size i) (entry i))) ↔
      ∃ s, ∀ n, Q n s := by
  rw [wellFounded_iff_isEmpty_descending_chain,not_isEmpty_iff]
  constructor
  · rintro ⟨f,e⟩
    have grow : StrictMono (fun n => size (f n)) := strictMono_nat_of_lt_succ fun n =>
      (e n).1.1.symm ▸ Nat.lt_succ_self _
    let s (i : ℕ) := entry (f (i+1)) i
    have stable (i n : ℕ) (hi : i < n) : entry (f n) i = s i := by
      induction n, hi using Nat.le_induction with
      | base => rfl
      | succ n hi ih => exact ((e n).1.2 i (Nat.le_trans hi (grow.id_le n))).trans ih
    refine ⟨s,fun n => (loc n (entry (f (n+1))) s
      (fun i hi => stable i _ (Nat.lt_succ_of_lt hi))).mp ?_⟩
    exact down n _ _ ((Nat.le_succ n).trans (grow.id_le _)) (e n).2
  · rintro ⟨s,hs⟩
    choose f len vals using node_exists s
    refine ⟨f,fun n => ⟨⟨by rw [len,len],?_⟩,?_⟩⟩
    · rw [len]
      exact fun i hi => (vals (n+1) i (Nat.lt_succ_of_lt hi)).trans (vals n i hi).symm
    · rw [len]
      exact (loc _ _ _ (vals (n+1))).mpr (hs _)

end Idempotent_Ultrafilters.Universe.Track
