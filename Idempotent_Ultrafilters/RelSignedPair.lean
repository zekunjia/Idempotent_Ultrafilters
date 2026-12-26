module

public import Idempotent_Ultrafilters.RelSignedHits
public import Idempotent_Ultrafilters.WordEndpoints

/-! # Two representatives of a sample mask for analytic joins -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Set

open Words Analytic
open scoped symmDiff Classical

variable {M : Set V} {F : Words.Family} {K : Bool → V}
  {A B D R S X Y : Set ℕ} {b c : Bool}

open MeasureTheory Law

variable {T : Tests} {s t : Sample}

/-- Zero is not a word code. Allow both paddings, so that a paired
witness gives an arbitrary difference at index zero as well. -/
def padded (a : Bool) (s : Sample) : Set ℕ :=
  {n | if n = 0 then a = true else Words.decode n ∈ support s.1}

theorem padded_mask (a : Bool) (s : Sample) : Arrays.mask (padded a s) = support s.1 := by
  ext w
  change (if encode w = 0 then a = true else Words.decode (encode w) ∈ support s.1) ↔ _
  rw [ite_eq_right (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (lo_lt_encode w))),decode_encode]

def Traced (M : Set V) (K : Bool → V) (T : Tests) (s : Sample) : Prop :=
  ∃ b, ∀ a, Adherent M K b (padded a s) (agreement T s)

theorem Traced.hit (u : Traced M K T s) (v : Traced M K T t)
    (h : TransitiveZF M) (hc : InternalChoice M)
    (mk : ∀ b, K b ∈ M) (cl : ∀ b, Closed M K b)
    (ma : A ∈ reals M) (mx : X ∈ reals M) (pair : Law.Paired T (Arrays.mask A) X s t) :
    Hit M K A X := by
  obtain ⟨b,hb⟩ := u
  obtain ⟨c,hc'⟩ := v
  apply reflect_pair h hc mk cl ma mx (hb false) (hc' (Decidable.decide (0 ∈ A)))
  · ext n
    by_cases e : n = 0
    · simp [e,padded,Set.mem_symmDiff]
    have p : Words.decode n ∈ support s.1 ∆ support t.1 ↔ n ∈ A := by
      rw [← pair.1]
      change encode (Words.decode n) ∈ A ↔ _
      rw [encode_decode e]
    simpa only [padded,Set.mem_symmDiff,mem_ofPred_eq,e,ite_false] using p
  · intro i
    obtain ⟨m,hm,hx,pass⟩ := Diagonal.high (pair.2 (Finset.range (i+1))) i
    exact ⟨m,hm,hx,fun j hj => by
      simpa only [agreement_cell] using pass j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩

end Idempotent_Ultrafilters.Universe.Rel.Profile
