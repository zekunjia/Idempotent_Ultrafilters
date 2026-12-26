module

public import Idempotent_Ultrafilters.ArraySection
public import Idempotent_Ultrafilters.UniverseReadAt

/-! # Coding whole instance-solution pairs by sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {K : V}

open Words

namespace Arrays

variable {R : Words.Family} {G : Set (Reservoir M)} {A B D : Set ℕ}

def numbers (W : Mask) := {i | i ≠ 0 ∧ Words.decode i ∈ W}

theorem mask_numbers (W : Mask) : mask (numbers W) = W := by
  ext s
  change (encode s ≠ 0 ∧ Words.decode (encode s) ∈ W) ↔ s ∈ W
  rw [decode_encode,and_iff_right (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt (lo_lt_encode s)))]

theorem mask_eq : mask A = mask B ↔ ∀ n : ℕ, n ≠ 0 → (n ∈ A ↔ n ∈ B) := by
  constructor
  · intro e n hn
    have a := Set.ext_iff.mp e (Words.decode n)
    change encode (Words.decode n) ∈ A ↔ encode (Words.decode n) ∈ B at a
    rwa [encode_decode hn] at a
  exact fun d => Set.ext fun s => d (encode s) (Nat.ne_of_gt
    (lt_of_le_of_lt (Nat.zero_le _) (lo_lt_encode s)))

variable {I : Instance} (S : Solution I)

/-- The support, the list of masks and the bits are the first three
fields. The remaining fields store the original reservoir, enumeration
and triangular array. No section masks or occurrences are stored. -/
noncomputable def fields : ℕ → V
  | 0 => real (range S.y)
  | 1 => omegaGraph (fun i => real (numbers (I.test i)))
  | 2 => real {n | S.bit n = true}
  | 3 => real I.X
  | 4 => omegaGraph (fun i => nat (S.y i))
  | _ => omegaGraph (fun i => omegaGraph fun j => nat (encode (S.w i j)))

noncomputable def record : V := omegaGraph (fields S)

def Internal (M : Set V) (R : Words.Family) :=
  ∃ x ∈ M, ∀ z : V, z ∈ x ↔ ∃ I, ∃ S : Solution I, R I S ∧ record S = z

theorem Internal.support (t : Internal M R) (h : TransitiveZF M)
    (I : Instance) (S : Solution I) (r : R I S) : range S.y ∈ reals M := by
  obtain ⟨x,hx,e⟩ := t
  have z := h.transitive hx ((e _).mpr ⟨I,S,r,rfl⟩)
  have b := (Term.param (n := 0) z).readAt (i := fun _ => 0)
    (Term.param (nat_mem_model h 0)) h
  have d : readAt (record S) 0 ∈ M := b.closed Fin.elim0 (fun i => Fin.elim0 i)
  rwa [record,readAt_graph,fields,← mem_reals] at d

end Arrays

end Idempotent_Ultrafilters.Universe
