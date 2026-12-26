module

public import Idempotent_Ultrafilters.ArrayRecord

/-! # Recovering occurrences, including section masks, from the stored data -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {K : V}

open Words

namespace Arrays

variable {R : Words.Family} {G : Set (Reservoir M)} {A B D : Set ℕ}

noncomputable def listed (z : V) (i : ℕ) := asReal (readAt (readAt z 1) i)

def flag (z : V) (i : ℕ) := nat i ∈ readAt z 2

def returns (z : V) (i : ℕ) : Set ℕ :=
  {s | ∃ j, mask (listed z j) = mask (blockSection (listed z i) s) ∧ flag z j}

def exhibits (z : V) (A Y : Set ℕ) :=
  readAt z 0 = real Y ∧
    ∃ i, flag z i ∧ (mask A = mask (listed z i) ∨ mask A = mask (returns z i))

variable {I : Instance} (S : Solution I)

theorem listed_eq (i : ℕ) : mask (listed (record S) i) = I.test i := by
  rw [listed,record,readAt_graph,fields,readAt_graph,asReal_real,mask_numbers]

theorem flag_eq (i : ℕ) : flag (record S) i ↔ S.bit i = true := by
  rw [flag,record,readAt_graph,fields,mem_real]
  rfl

theorem returns_eq (i : ℕ) : mask (returns (record S) i) = S.sharp i := by
  ext s
  change (∃ j, mask (listed (record S) j) =
    mask (blockSection (listed (record S) i) (encode s)) ∧ flag (record S) j) ↔ _
  simp only [← section_mask,listed_eq,flag_eq]
  rfl

theorem displays (A Y : Set ℕ) :
    exhibits (record S) A Y ↔ range S.y = Y ∧ ∃ i, S.bit i = true ∧
      (mask A = I.test i ∨ mask A = S.sharp i) := by
  have d : readAt (record S) 0 = real (range S.y) := by rw [record,readAt_graph,fields]
  simp only [exhibits,d,real_inj.eq_iff,flag_eq,listed_eq,returns_eq]

theorem occurs_iff {x : V} (e : ∀ z : V, z ∈ x ↔ ∃ I, ∃ S : Solution I, R I S ∧ record S = z)
    (A Y : Set ℕ) : Occurs R (mask A) true Y ↔ ∃ z ∈ x, exhibits z A Y := by
  constructor
  · rintro ⟨I,S,r,y,t⟩
    exact ⟨_,(e _).mpr ⟨I,S,r,rfl⟩,(displays S A Y).mpr ⟨y,t⟩⟩
  · rintro ⟨z,hz,d⟩
    obtain ⟨I,S,r,rfl⟩ := (e z).mp hz
    exact ⟨I,S,r,(displays S A Y).mp d⟩

end Arrays

end Idempotent_Ultrafilters.Universe
