module

public import Idempotent_Ultrafilters.LambdaRegions

/-! # Uniform open approximations with an internal sequence of dense requirements -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Frame indexed}

/-- One numerical argument is available for coding any finite tuple.
The exceptional dense sets have one common index, independent of that tuple. -/
def Approx (C : Frame indexed) (P : C.Num → C.Real → Prop) :=
  ∃ O D : C.Num → C.Num → Prop, Binary C O ∧ (∀ i, C.Up (O i)) ∧
    Binary C D ∧ (∀ i, C.Up (D i)) ∧ (∀ i, C.Dense (D i)) ∧
    ∀ X, C.Bits X → (∀ i, C.Hits X (D i)) → ∀ j, P j X ↔ C.Hits X (O j)

variable {P Q : C.Num → C.Real → Prop} {O : C.Num → C.Num → Prop}

def Avoid (C : Frame indexed) (P : C.Num → Prop) (p : C.Num) :=
  ∀ q, C.Prefix p q → ¬ P q

def Decision (C : Frame indexed) (P : C.Num → Prop) (p : C.Num) := P p ∨ C.Avoid P p

theorem avoid_up (C : Frame indexed) (A : C.Num → Prop) : C.Up (C.Avoid A) :=
  fun _ _ pq h r qr => h r (pq.trans qr)

theorem decision_up {A : C.Num → Prop} (a : C.Up A) : C.Up (C.Decision A) :=
  fun _ _ h => Or.imp (a h) (C.avoid_up A h)

theorem decision_dense (C : Frame indexed) (A : C.Num → Prop) : C.Dense (C.Decision A) := by
  intro p
  by_cases h : ∃ q, C.Prefix p q ∧ A q
  · obtain ⟨q,e,g⟩ := h
    exact ⟨q,e,Or.inl g⟩
  exact ⟨p,C.prefix_refl _,Or.inr fun q pq a => h ⟨q,pq,a⟩⟩

theorem avoid_test (hu : C.Projects) (h : Binary C O) :
    Binary C fun i => C.Avoid (O i) := by
  unfold Binary Avoid
  apply Numeric.all hu
  exact (Poly.last.wk.prefix Poly.last).imp (h.on Poly.last.wk.wk Poly.last).neg

theorem decision_test (hu : C.Projects) (h : Binary C O) :
    Binary C fun i => C.Decision (O i) := Numeric.or h (avoid_test hu h)

theorem hits_avoid {A : C.Num → Prop} {X : C.Real} (up : C.Up A)
    (hit : C.Hits X (C.Decision A)) : ¬ C.Hits X A ↔ C.Hits X (C.Avoid A) := by
  constructor
  · rintro d
    obtain ⟨p,a,h⟩ := hit
    exact ⟨p,a,h.resolve_left (fun e => d ⟨p,a,e⟩)⟩
  · intro d e
    obtain ⟨p,_,z,k⟩ := e.inter d up (C.avoid_up A)
    exact k p (C.prefix_refl _) z

namespace Approx

theorem congr (h : C.Approx P) (e : ∀ i X, C.Bits X → (P i X ↔ Q i X)) : C.Approx Q := by
  obtain ⟨O,D,b,t,d,r,f,g⟩ := h
  exact ⟨O,D,b,t,d,r,f,fun X bx m i => (e i X bx).symm.trans (g X bx m i)⟩

theorem neg (h : C.Approx P) (hu : C.Projects) : C.Approx fun i X => ¬ P i X := by
  obtain ⟨O,D,b,t,d,r,f,g⟩ := h
  refine ⟨fun i => C.Avoid (O i), fun i p => D i p ∧ C.Decision (O i) p,
    avoid_test hu b,fun _ => C.avoid_up _, Numeric.and d (decision_test hu b),
    fun i => (r i).inter (decision_up (t i)),
    fun i => (f i).inter (C.decision_dense _) (r i),?_⟩
  intro X bx m i
  have n (j) : C.Hits X (D j) := by
    obtain ⟨p,a,h,_⟩ := m j
    exact ⟨p,a,h⟩
  obtain ⟨p,a,_,e⟩ := m i
  exact (not_congr (g X bx n i)).trans (hits_avoid (t i) ⟨p,a,e⟩)

end Approx

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
