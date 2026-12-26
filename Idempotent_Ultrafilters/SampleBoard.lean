module

public import Idempotent_Ultrafilters.SampleDiagram
public import Idempotent_Ultrafilters.SampleFacts
public import Idempotent_Ultrafilters.SampleGenericAntichain

/-! # A countable presentation of ground decisions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample

open ForcingName Set

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S}

/-- The enumerations are external to the ground. They may contain repetitions. -/
structure Board (N : SampleNames S) where
  p : ℕ → I
  onto : Function.Surjective p
  label : ℕ → V
  entry : ∀ i, label i ∈ N.labels
  full : ∀ z ∈ N.labels, ∃ i, label i = z
  maskLabel : V
  mask_mem : maskLabel ∈ N.labels
  positive : V
  pos_mem : positive ∈ B
  tests : ℕ → V
  ground : ∀ i, tests i ∈ B
  dense : ∀ i, Dense {q | S.code q ∈ tests i}
  refines : ∀ t ∈ B, Dense {q | S.code q ∈ t} →
    ∃ i, ∀ q, S.code q ∈ tests i → S.code q ∈ t

namespace Board

variable (D : Board N)

def diagram : Diagram where
  le i j := D.p i ≤ D.p j
  compatible i j := Site.Together (D.p i) (D.p j)
  request n i := S.code (D.p i) ∈ D.tests n
  mask b i j := S.Says (S.region N.rows (ZFSet.pair D.maskLabel (nat j))) (D.p i) b
  row b i j m := ∃ a c : Bool, (a = c ↔ b = true) ∧
    S.Says (S.region N.yes (D.label j)) (D.p i) a ∧
    S.Says (S.region N.rows (ZFSet.pair (D.label j) (nat m))) (D.p i) c
  sign b i := S.Says D.positive (D.p i) b

def Indexed (W : Set V) : Prop :=
  omegaGraph (fun i => S.code (D.p i)) ∈ W ∧ omegaGraph D.label ∈ W ∧ omegaGraph D.tests ∈ W

end Board

end Idempotent_Ultrafilters.Universe.Sample
