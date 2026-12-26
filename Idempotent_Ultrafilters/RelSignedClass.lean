module

public import Idempotent_Ultrafilters.RelSignedArray
public import Idempotent_Ultrafilters.RelProfileLaw

/-! # Soundness of signed analytic joins for internally total arrays -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Set

open Words Analytic
open scoped symmDiff Classical

variable {M : Set V} {F : Words.Family} {K : Bool → V}
  {A B D R S X Y : Set ℕ} {b c : Bool}

/-- A sign must be valid on every internal set eventually satisfying
each row of its agreement matrix. -/
def ArraySound (M : Set V) (K : Bool → V) (F : Words.Family) :=
  ∀ b, ∀ A ∈ reals M, ∀ R ∈ reals M, RelWitness K b A R →
    ∀ Y ∈ reals M, Y.Infinite →
    (∀ i, ∃ n, ∀ m ∈ Y, n ≤ m → Bases.cell i m ∈ R) →
    SoundOn F (Arrays.mask A) b Y

theorem ArraySound.both (u : ArraySound M K F) (h : TransitiveZF M)
    (int : Arrays.Internal M F) (tot : Arrays.Total M F) (co : Coherent F)
    (ma : A ∈ reals M) (mb : B ∈ reals M) (mr : R ∈ reals M) (ms : S ∈ reals M)
    (x : RelWitness K b A R) (y : RelWitness K c B S)
    (my : Y ∈ reals M) (yi : Y.Infinite) {k} (cv : Covers R S Y k) :
    SoundOn F (Arrays.mask (A ∆ B)) (b ^^ c) Y :=
  xor_internal h int tot co ma mb my
    (u _ _ ma _ mr x _ my yi (fun i => ⟨k i,fun m hm t => (cv i m hm t).1⟩))
    (u _ _ mb _ ms y _ my yi (fun i => ⟨k i,fun m hm t => (cv i m hm t).2⟩))

theorem ArraySound.positive (u : ArraySound M K F) (h : TransitiveZF M)
    (int : Arrays.Internal M F) (tot : Arrays.Total M F) (co : Coherent F)
    (my : Y ∈ reals M) (yi : Y.Infinite) (p : Projects M (Join K) A Y) :
    SoundOn F (Arrays.mask A) true Y := by
  obtain ⟨z,mz,a,b,rfl,cv⟩ := p
  have t := track_mem h mz
  exact u.both h int tot co (t 0) (t 1) (t 2) (t 3) a b my yi cv

end Idempotent_Ultrafilters.Universe.Rel.Profile
