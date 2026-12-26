module

public import Idempotent_Ultrafilters.LambdaOpenCode

/-! # Closing uniform open approximations under numerical syntax -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Frame indexed} {P Q : C.Num → C.Real → Prop}

namespace Approx

theorem conj (a : C.Approx P) (b : C.Approx Q) :
    C.Approx fun i X => P i X ∧ Q i X := by
  obtain ⟨O,D,o,t,d,r,f,g⟩ := a
  obtain ⟨L,E,l,w,e,s,m,h⟩ := b
  refine ⟨fun i p => O i p ∧ L i p,fun i p => D i p ∧ E i p,Numeric.and o l,
    fun i => (t i).inter (w i),Numeric.and d e,fun i => (r i).inter (s i),
    fun i => (f i).inter (m i) (r i),?_⟩
  intro X bx n i
  have k (j) : C.Hits X (D j) ∧ C.Hits X (E j) := by
    obtain ⟨p,q,u,v⟩ := n j
    exact ⟨⟨p,q,u⟩,p,q,v⟩
  change (P i X ∧ Q i X) ↔ _
  rw [g X bx (fun j => (k j).1),h X bx (fun j => (k j).2)]
  exact ⟨fun ⟨u,v⟩ => u.inter v (t i) (w i),fun ⟨p,q,u,v⟩ => ⟨⟨p,q,u⟩,p,q,v⟩⟩

theorem imp (a : C.Approx P) (b : C.Approx Q) (hu : C.Projects) :
    C.Approx fun i X => P i X → Q i X :=
  ((a.conj (b.neg hu)).neg hu).congr fun _ _ _ => by tauto

theorem ex (hu : C.Projects) (P : C.Num → C.Real → C.Num → Prop)
    (a : C.Approx fun i X => P (C.left i) X (C.right i)) :
    C.Approx fun i X => ∃ z, P i X z := by
  obtain ⟨O,D,o,t,d,r,f,g⟩ := a
  refine ⟨fun i p => ∃ z, O (C.pair i z) p,D,?_,?_,d,r,f,?_⟩
  · unfold Binary
    apply Numeric.ex hu
    exact o.on (Poly.last.wk.wk.pair Poly.last) Poly.last.wk
  · rintro i p q h ⟨z,zp⟩
    exact ⟨z,t _ h zp⟩
  · intro X bx n i
    have k (z) : P i X z ↔ C.Hits X (O (C.pair i z)) := by
      simpa only [left_pair,right_pair] using g X bx n (C.pair i z)
    exact ⟨fun ⟨z,j⟩ => by
      obtain ⟨p,hp,op⟩ := (k z).mp j
      exact ⟨p,hp,z,op⟩,
      fun ⟨p,hp,z,op⟩ => ⟨z,(k z).mpr ⟨p,hp,op⟩⟩⟩

theorem all (hu : C.Projects) (P : C.Num → C.Real → C.Num → Prop)
    (a : C.Approx fun i X => P (C.left i) X (C.right i)) :
    C.Approx fun i X => ∀ z, P i X z :=
  ((ex hu (fun i X z => ¬ P i X z) (a.neg hu)).neg hu).congr fun _ _ _ => by simp

end Approx

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
