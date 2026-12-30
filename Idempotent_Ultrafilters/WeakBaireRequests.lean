module

public import Idempotent_Ultrafilters.LambdaBaireInternal

/-! # Dense finite simultaneous requests in non-indexed numerical frames

All changes of address are handled by the argument of the universal
quantifier on requests, so no induction over arbitrary words is needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op

variable {C : Frame false} {A : C.Num → C.Num → Prop}

def requests : Op C → (C.Num → C.Num → Prop) → C.Num → C.Num → Prop
  | .test .. | .read => fun _ _ _ => True
  | .neg p => fun O z w => p.requests O z w ∧ C.Decision (p.opened O z) w
  | .conj p q => fun O z w => p.requests O z w ∧ q.requests O z w
  | .ex p | .pre _ _ p => p.requests

theorem requests_dense (p : Op C) (u : ∀ z, C.Up (A z)) (z : C.Num) :
    C.Up (p.requests A z) ∧ C.Dense (p.requests A z) := by
  induction p with
  | test | read => exact ⟨fun _ _ _ h => h,fun w => ⟨w,C.prefix_refl w,trivial⟩⟩
  | ex _ ih | pre _ _ _ ih => exact ih
  | neg p ih => exact ⟨ih.1.inter (decision_up (p.up u z)),
      ih.2.inter (C.decision_dense _) ih.1⟩
  | conj _ _ ih jh => exact ⟨ih.1.inter jh.1,ih.2.inter jh.2 ih.1⟩

private theorem hits_left {X : C.Real} {P Q : C.Num → Prop}
    (m : C.Hits X (fun z => P z ∧ Q z)) : C.Hits X P := by
  obtain ⟨w,f,g,_⟩ := m
  exact ⟨w,f,g⟩

private theorem hits_right {X : C.Real} {P Q : C.Num → Prop}
    (m : C.Hits X (fun z => P z ∧ Q z)) : C.Hits X Q := by
  obtain ⟨w,f,_,g⟩ := m
  exact ⟨w,f,g⟩

theorem eval_of_requests {X : C.Real} {Y : C.Num → Prop}
    (u : ∀ z, C.Up (A z)) (a : ∀ z, Y z ↔ C.Hits X (A z)) (p : Op C)
    (m : ∀ z, C.Hits X (p.requests A z)) (z : C.Num) :
    p.eval Y z ↔ C.Hits X (p.opened A z) := by
  induction p generalizing z with
  | test P _ => exact ⟨fun e => ⟨_,C.empty_along X,e⟩,fun ⟨_,_,e⟩ => e⟩
  | read => exact a z
  | neg p ih =>
    exact (not_congr (ih (fun j => hits_left (m j)) z)).trans
      (hits_avoid (p.up u z) (hits_right (m z)))
  | conj p q ih jh =>
    refine (and_congr (ih (fun j => hits_left (m j)) z)
      (jh (fun j => hits_right (m j)) z)).trans ?_
    exact ⟨fun ⟨b,c⟩ => b.inter c (p.up u z) (q.up u z),fun r => ⟨hits_left r,hits_right r⟩⟩
  | ex p ih =>
    rw [eval]
    refine (exists_congr fun j => ih m (C.pair z j)).trans ?_
    exact ⟨fun ⟨j,w,d,t⟩ => ⟨w,d,j,t⟩,fun ⟨w,d,j,t⟩ => ⟨j,w,d,t⟩⟩
  | pre f _ _ ih => exact ih m (f z)


end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op
