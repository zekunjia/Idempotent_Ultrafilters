module

public import Idempotent_Ultrafilters.LambdaOpenCode

/-! # Uniform two-sided open codes with optional disjointness -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

/-- Each index has positive and negative open tests whose union is dense.
Both tests must be sound on the same set of binary inputs meeting the
dense requirements. Disjointness, when requested, holds at every string. -/
def Baire (C : Frame indexed) (P : C.Num → C.Real → Prop) (disjoint : Bool) : Prop :=
  ∃ A B D : C.Num → C.Num → Prop,
    Binary C A ∧ Binary C B ∧ Binary C D ∧
    (∀ i, C.Up (A i)) ∧ (∀ i, C.Up (B i)) ∧ (∀ i, C.Up (D i)) ∧
    (∀ i, C.Dense fun p => A i p ∨ B i p) ∧
    (disjoint = true → ∀ i p, A i p → ¬ B i p) ∧
    (∀ i, C.Dense (D i)) ∧
    ∀ X, C.Bits X → (∀ i, C.Hits X (D i)) → ∀ i,
      (C.Hits X (A i) → P i X) ∧ (C.Hits X (B i) → ¬ P i X)

variable {C : Frame indexed} {P : C.Num → C.Real → Prop} {d : Bool}

theorem Approx.baire (h : C.Approx P) (hu : C.Projects) : C.Baire P true := by
  obtain ⟨A,D,a,ua,b,ud,dd,ok⟩ := h
  refine ⟨A,fun i => C.Avoid (A i),D,a,avoid_test hu a,b,ua,fun _ => C.avoid_up _,ud,
    fun i => C.decision_dense (A i),fun _ _ p hp no => no p (C.prefix_refl _) hp,dd,?_⟩
  intro X bits hits i
  refine ⟨(ok X bits hits i).mpr,fun avoid yes => ?_⟩
  obtain ⟨p,_,here,no⟩ := ((ok X bits hits i).mp yes).inter avoid (ua i) (C.avoid_up _)
  exact no p (C.prefix_refl _) here

theorem Baire.approx (h : C.Baire P d) : C.Approx P := by
  obtain ⟨A,B,D,a,b,c,ua,ub,ud,den,_,dd,ok⟩ := h
  refine ⟨A,fun i p => D i p ∧ (A i p ∨ B i p),a,ua,
    Numeric.and c (Numeric.or a b),fun i =>
      (ud i).inter (fun _ _ pq => Or.imp (ua i pq) (ub i pq)),
    fun i => (dd i).inter (den i) (ud i),?_⟩
  intro X bits hits i
  have m (j) : C.Hits X (D j) := by
    obtain ⟨p,s,hp,_⟩ := hits j
    exact ⟨p,s,hp⟩
  obtain ⟨yes,no⟩ := ok X bits m i
  refine ⟨fun h => ?_,yes⟩
  obtain ⟨p,s,_,hp⟩ := hits i
  exact ⟨p,s,hp.resolve_right fun hb => no ⟨p,s,hb⟩ h⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
