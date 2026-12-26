module

public import Idempotent_Ultrafilters.Reading
public import Idempotent_Ultrafilters.NumericEndpoints
public import Idempotent_Ultrafilters.UniverseGeneric

/-! # Meeting countably many additional array requirements -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {K : V}

open Words

namespace Arrays

variable {R : Words.Family} {G : Set (Reservoir M)} {A B D : Set ℕ}

/-- A mask with numerical codes for its words. The unused code zero
does not affect any of the tests. -/
def mask (A : Set ℕ) : Mask := encode ⁻¹' A

def panel (M : Set V) (R : Words.Family) (A B D : Set ℕ) : Set (Reservoir M) :=
  {p | ∃ I, ∃ S : Solution I, R I S ∧ range S.y = p.val ∧
    mask A ∈ range I.test ∧ mask B ∈ range I.test ∧ mask D ∈ range I.test}

def Rich (M : Set V) (R : Words.Family) : Prop :=
  ∀ A ∈ reals M, ∀ B ∈ reals M, ∀ D ∈ reals M,
    ForcingName.Dense (panel M R A B D)

def Ready (R : Words.Family) (G : Set (Reservoir M)) : Prop :=
  ∀ A ∈ reals M, ∀ B ∈ reals M, ∀ D ∈ reals M, ∃ p ∈ G, p ∈ panel M R A B D

theorem Rich.generic (ht : Rich M R) (hc : M.Countable) (p : Reservoir M) :
    ∃ G : Set (Reservoir M), Generic G ∧ p ∈ G ∧ Ready R G := by
  have hr : (reals M).Countable := hc.preimage real_inj
  let P (v : Set ℕ × Set ℕ × Set ℕ) := panel M R v.1 v.2.1 v.2.2
  have e := (tests_countable hc).union ((hr.prod (hr.prod hr)).image P)
  obtain ⟨G,f,hp,d⟩ := exists_filter p e (by
    rintro T (t | ⟨⟨A,B,D⟩,⟨ha,hb,hd⟩,rfl⟩)
    · exact t.1
    exact ht A ha B hb D hd)
  exact ⟨G,⟨f,fun T t => d T (.inl t)⟩,hp,fun A ha B hb D hd =>
    d _ (.inr ⟨(A,B,D),⟨ha,hb,hd⟩,rfl⟩)⟩

theorem Ready.sample (a : Ready R G) (ha : A ∈ reals M) (hb : B ∈ reals M)
    (hd : D ∈ reals M) :
    ∃ I, ∃ S : Solution I, R I S ∧ range S.y ∈ genericFamily G ∧
      mask A ∈ range I.test ∧ mask B ∈ range I.test ∧ mask D ∈ range I.test := by
  obtain ⟨p,hp,I,S,r,e,tests⟩ := a A ha B hb D hd
  exact ⟨I,S,r,⟨p,hp,e.symm⟩,tests⟩

end Arrays

end Idempotent_Ultrafilters.Universe
