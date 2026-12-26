module

public import Idempotent_Ultrafilters.ArrayAlgebra
public import Idempotent_Ultrafilters.ArraySection

/-! # Totality on internal Boolean section algebras gives dense panels -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set

/-- Only internally enumerated tests on internal reservoirs are required.
The instance already supplies closure under complements and sections. -/
def Total (M : Set V) (R : Words.Family) : Prop :=
  ∀ I : Words.Instance, I.X ∈ reals M →
    (∃ f : ℕ → Set ℕ, omegaGraph (fun n => real (f n)) ∈ M ∧
      ∀ i, mask (f i) = I.test i) →
    (∀ i j, I.test i ∩ I.test j ∈ range I.test) →
    ∃ S : Words.Solution I, R I S

theorem Total.rich {M : Set V} {R : Words.Family} (t : Total M R)
    (h : TransitiveZF M)
    (supp : ∀ I, ∀ S : Words.Solution I, R I S → range S.y ∈ reals M) :
    Rich M R := by
  intro A ha B hb D hd p
  obtain ⟨f,hf,a,b,d,com,inter,sect⟩ := array_tests h ha hb hd
  have cover {X : Set ℕ} (hx : X ∈ range f) : mask X ∈ range (fun i => mask (f i)) := by
    obtain ⟨i,rfl⟩ := hx
    exact ⟨i,rfl⟩
  let I : Words.Instance := {
    X := p.val
    inf := p.inf
    test := fun i => mask (f i)
    comp := fun i => cover (com i)
    sect := fun i s => by
      rw [section_mask]
      exact cover (sect i (Words.encode s)) }
  obtain ⟨S,r⟩ := t I p.mem ⟨f,hf,fun _ => rfl⟩ fun i j => cover (inter i j)
  let q : Reservoir M := ⟨range S.y,supp I S r,infinite_range_of_injective S.inc.injective⟩
  exact ⟨q,⟨I,S,r,rfl,cover a,cover b,cover d⟩,
    Reservoir.of_subset (range_subset_iff.mpr S.inside)⟩

end Idempotent_Ultrafilters.Universe.Arrays
