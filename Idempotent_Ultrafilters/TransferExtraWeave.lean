module

public import Idempotent_Ultrafilters.LawRegularSample
public import Idempotent_Ultrafilters.TransferExtraParameters
public import Idempotent_Ultrafilters.WordEndpoints

/-! # Paired numbering of the mask and profile of a sample -/

@[expose] public section

namespace Idempotent_Ultrafilters

namespace Words

/-- Dropping the unused zero code gives a bijection with all indices. -/
def numbers : Word ≃ ℕ where
  toFun s := encode s - 1
  invFun n := decode (n+1)
  left_inv s := by
    change decode (encode s - 1 + 1) = s
    have h := lo_lt_encode s
    rw [show encode s - 1 + 1 = encode s by omega, decode_encode]
  right_inv n := by
    change encode (decode (n+1)) - 1 = n
    rw [encode_decode (Nat.succ_ne_zero n)]
    omega

@[simp] theorem numbers_apply (s : Word) : numbers s = encode s - 1 := rfl

@[simp] theorem numbers_symm_apply (n : ℕ) : numbers.symm n = decode (n+1) := rfl

end Words

namespace Universe.Dyadic

open ForcingName Set Words

/-- Reading the two tracks by parity does not require either track to
reserve a dummy coordinate. -/
def weave (c : Word ≃ ℕ) : Index :=
  Equiv.natSumNatEquivNat.symm.trans (Equiv.sumCongr c.symm (Equiv.refl ℕ))

@[simp] theorem weave_even (c : Word ≃ ℕ) (i : ℕ) :
    weave c (i+i) = Sum.inl (c.symm i) := by
  have e : i+i = Equiv.natSumNatEquivNat (Sum.inl i) := by
    rw [Equiv.natSumNatEquivNat_apply]; exact (two_mul i).symm
  rw [e,weave,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

@[simp] theorem weave_odd (c : Word ≃ ℕ) (i : ℕ) :
    weave c (i+i+1) = Sum.inr i := by
  have e : i+i+1 = Equiv.natSumNatEquivNat (Sum.inr i) := by
    rw [Equiv.natSumNatEquivNat_apply]; exact congrArg (· + 1) (two_mul i).symm
  rw [e,weave,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem sampleCode_weave (c : Word ≃ ℕ) (s : Law.Sample) :
    sampleCode (weave c) s = SeedCode.zip {i | s.1 (c.symm i) = true} {i | s.2 i = true} := by
  ext j
  change (Law.Cube.pack s (weave c j) = true ↔ _)
  have cases : (∃ i, j = i+i) ∨ ∃ i, j = i+i+1 := by
    by_cases e : j % 2 = 0
    · exact Or.inl ⟨j/2, by omega⟩
    · exact Or.inr ⟨j/2, by omega⟩
  rcases cases with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [weave_even, SeedCode.zip_even]; rfl
  · rw [weave_odd, SeedCode.zip_odd]; rfl

theorem sample_parts {M : Set V} (h : TransitiveZF M) {c : Word ≃ ℕ} {s : Law.Sample}
    (m : sampleCode (weave c) s ∈ reals M) :
    {i | s.1 (c.symm i) = true} ∈ reals M ∧ {i | s.2 i = true} ∈ reals M :=
  SeedCode.unzip_mem h ((sampleCode_weave c s) ▸ m)

end Universe.Dyadic

end Idempotent_Ultrafilters
