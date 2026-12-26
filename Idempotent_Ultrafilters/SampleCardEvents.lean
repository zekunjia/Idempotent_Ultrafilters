module

public import Idempotent_Ultrafilters.SampleCard

/-! # Events decided by a request -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Card

open ForcingName Set

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S} {z L U r : V}

noncomputable def mask (N : SampleNames S) (z r : V) :=
  S.region N.rows (ZFSet.pair z (nat (pos r)))

noncomputable def answer (N : SampleNames S) (r : V) := S.region N.yes (name r)

noncomputable def digit (N : SampleNames S) (r : V) :=
  S.region N.rows (ZFSet.pair (name r) (nat (col r)))

def Win (N : SampleNames S) (r p : V) :=
  p ∈ S.down (answer N r) ↔ p ∈ S.down (digit N r)

/-- One table on all allowed requests. Only options of allowed
requests have prescribed readings. -/
structure Represents (N : SampleNames S) (z L U : V) (T : MenuTable) : Prop where
  compatible : ∀ r ∈ U, ∀ t ∈ U, ∀ i j : ℕ,
    ZFSet.pair (ZFSet.pair r (nat i)) (ZFSet.pair t (nat j)) ∈ T.compat ↔
      S.Overlap (option r i) (option t j)
  masks : ∀ r ∈ U, ∀ i : ℕ,
    ZFSet.pair r (nat i) ∈ T.mask ↔ option r i ∈ S.down (mask N z r)
  bits : ∀ r ∈ U, ∀ i : ℕ,
    ZFSet.pair r (nat i) ∈ T.bit ↔ option r i ∈ S.down L
  rows : ∀ r ∈ U, ∀ i : ℕ,
    ZFSet.pair r (nat i) ∈ T.row ↔ Win N r (option r i)

end Idempotent_Ultrafilters.Universe.Sample.Card
