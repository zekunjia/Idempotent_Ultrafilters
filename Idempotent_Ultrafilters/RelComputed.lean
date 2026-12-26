module

public import Idempotent_Ultrafilters.RelTestDef

/-! # Positive tests computed by well-founded iteration of an internal limit -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

def Increasing (M : Set V) (u : Mixed.Family) : Prop :=
  ∀ A ∈ reals M, ∀ B ∈ reals M, A ⊆ B → A ∈ u → B ∈ u

inductive Computed (M : Set V) (p : Mixed.Family) : Mixed.Family → Prop where
  | leaf {r : Mixed.Family} (hr : family r ∈ M) (ht : Finitary M r)
      (hm : Increasing M r) : Computed M p r
  | node {r : Mixed.Family} {f : ℕ → Mixed.Family} (hr : family r ∈ M)
      (hf : Seq M f) (e : Limits M p r f)
      (hg : ∀ i, Computed M p (f i)) : Computed M p r

theorem Computed.internal (hg : Computed M p r) : family r ∈ M := by
  cases hg with
  | leaf hr _ _ | node hr _ _ _ => exact hr

theorem Computed.increasing (hg : Computed M p r) (h : TransitiveZF M)
    (hp : Mixed.FreeOn (reals M) p) : Increasing M r := by
  induction hg with
  | leaf _ _ hm => exact hm
  | node _ hf e _ ih =>
    intro A ha B hb sub ea
    exact (e B hb).mpr (hp.upward ((e A ha).mp ea) (hf.test_mem h hb)
      (fun i ai => ih i A ha B hb sub ai))

end Idempotent_Ultrafilters.Universe.Rel
