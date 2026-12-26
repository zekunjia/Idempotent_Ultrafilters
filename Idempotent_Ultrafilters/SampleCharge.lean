module

public import Idempotent_Ultrafilters.SampleBoardMass
public import Idempotent_Ultrafilters.SetFinite
public import Idempotent_Ultrafilters.UniverseWellOrder

/-! # Reading finite charge comparisons from a ground table -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Board

open ForcingName Set MeasureTheory

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S}
  {D : Board N}

/-- The conditions tested by a finite initial part of one request.
The enumeration itself need not be in the ground. -/
private def block (D : Board N) (i n : ℕ) : V :=
  ZFSet.sep (fun x => x ∈ D.tests i ∧ ∃ j < n, S.code (D.p j) = x) S.carrier

private theorem block_finite (D : Board N) (i n : ℕ) : FiniteV (block D i n) := by
  apply ((finite_Iio n).image (fun j => S.code (D.p j))).subset
  intro x hx
  exact (ZFSet.mem_sep.mp hx).2.2

private theorem block_term (ix : D.Indexed W) (h : TransitiveZF W) (sub : B ⊆ W)
    {k : ℕ} {i n : Env k → ℕ} (hi : Number W i) (hn : Number W n) :
    Term W fun v => block D (i v) (n v) := by
  unfold block
  apply WellOrdering.restrictTerm h (sub S.inside)
  apply ((first W k).mem (Diagonal.term h ix.2.2 hi.lift)).and
  apply exNat h
  have j := (first W (k+1)).num h
  exact ((j.mem hn.lift.lift).congr fun _ _ => nat_mem).and
    ((Diagonal.term h ix.1 j).eq (first W k).weaken)

private theorem block_union (D : Board N) (E : I → Set Law.Sample) (i n : ℕ) :
    (⋃ p ∈ {p | S.code p ∈ block D i n}, E p) =
      ⋃ j < n, D.diagram.events (D.realization E) i j := by
  ext s
  simp only [mem_iUnion,mem_ofPred_eq,block,ZFSet.mem_sep]
  constructor
  · rintro ⟨p,⟨_,req,j,hj,eq⟩,hp⟩
    obtain rfl := S.inj eq
    exact ⟨j,hj,hp,req⟩
  · rintro ⟨j,hj,hs,req⟩
    exact ⟨D.p j,⟨S.point _,req,j,hj,rfl⟩,hs⟩

theorem Indexed.affordable (ix : D.Indexed W) (hb : TransitiveZF B)
    (h : TransitiveZF W) (sub : B ⊆ W) {μ : Measure Law.Sample}
    {E : I → Set Law.Sample} {L : V} (wl : L ∈ B)
    (charge : ∀ X ∈ B, X ⊆ S.carrier → FiniteV X → ∀ n : ℕ,
      ZFSet.pair X (nat n) ∈ L ↔ μ (⋃ p ∈ {p | S.code p ∈ X}, E p)ᶜ < 1 / 2 ^ (n+3)) :
    Diagonal.BinaryTest W (SampleBudget.Affordable μ (D.diagram.events (D.realization E))) := by
  intro k i n hi hn
  apply ((Term.param (sub wl)).relation (block_term ix h sub hi hn) hi h).congr
  intro v _
  have fin := block_finite D (i v) (n v)
  have subset : block D (i v) (n v) ⊆ S.carrier := fun _ hz => (ZFSet.mem_sep.mp hz).1
  have mem := finiteV_mem hb fin (fun _ hz => hb.transitive S.inside (subset hz))
  rw [charge _ mem subset fin, block_union]
  rfl

end Idempotent_Ultrafilters.Universe.Sample.Board
