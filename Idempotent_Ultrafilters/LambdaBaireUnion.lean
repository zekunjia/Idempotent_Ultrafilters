module

public import Idempotent_Ultrafilters.LambdaDisjointCode
public import Idempotent_Ultrafilters.LambdaOpenClash

/-! # Dense-below tests for unions of disjoint two-sided codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool} {C : Frame indexed} {Γ Δ Θ : Ctx} {σ τ : Ty}

def DenseBelow (C : Frame indexed) (P : C.Num → Prop) (p : C.Num) :=
  ∀ q, C.Prefix p q → ∃ r, C.Prefix q r ∧ P r

def PosUnion (A : C.Num → C.Num → Prop) (p : C.Num) := ∃ i, A i p

def NegUnion (C : Frame indexed) (B : C.Num → C.Num → Prop) (p : C.Num) :=
  ∀ i, C.DenseBelow (B i) p

variable {A B : C.Num → C.Num → Prop}

theorem negUnion_eq (ha : ∀ i, C.Up (A i))
    (den : ∀ i, C.Dense fun p => A i p ∨ B i p) (dis : ∀ i p, A i p → ¬ B i p) :
    C.NegUnion B = C.Avoid (PosUnion A) := by
  funext p
  apply propext
  constructor
  · rintro d q pq ⟨i,yes⟩
    obtain ⟨r,qr,no⟩ := d i q pq
    exact dis i r (ha i qr yes) no
  · intro h i q pq
    obtain ⟨r,qr,a⟩ := den i q
    exact ⟨r,qr,a.resolve_left fun b => h r (pq.trans qr) ⟨i,b⟩⟩

theorem union_tests (hu : C.Projects) (a : C.Binary A) (ha : ∀ i, C.Up (A i))
    (den : ∀ i, C.Dense fun p => A i p ∨ B i p) (dis : ∀ i p, A i p → ¬ B i p) :
    C.Binary (fun _ => PosUnion A) ∧ C.Binary (fun _ => C.NegUnion B) := by
  rw [negUnion_eq ha den dis]
  have t : C.Binary (fun _ => PosUnion A) := by
    unfold Binary PosUnion
    apply Numeric.ex hu
    exact a.on Poly.last Poly.last.wk
  exact ⟨t,avoid_test hu t⟩

theorem baire_union (ha : ∀ i, C.Up (A i))
    (den : ∀ i, C.Dense fun p => A i p ∨ B i p) (dis : ∀ i p, A i p → ¬ B i p) :
    C.Up (PosUnion A) ∧ C.Up (C.NegUnion B) ∧
    (∀ p, PosUnion A p → ¬ C.NegUnion B p) ∧
    C.Dense (fun p => PosUnion A p ∨ C.NegUnion B p) ∧
    ∀ X, C.Hits X (C.NegUnion B) → (∀ i, C.Hits X (fun p => A i p ∨ B i p)) →
      ∀ i, C.Hits X (B i) ∧ ¬ C.Hits X (A i) := by
  rw [negUnion_eq ha den dis]
  have up : C.Up (PosUnion A) := by
    rintro p q e ⟨i,d⟩
    exact ⟨i,ha i e d⟩
  refine ⟨up,C.avoid_up _,fun p a n => n p (C.prefix_refl _) a,C.decision_dense _,?_⟩
  intro X x h i
  have no : ¬ C.Hits X (A i) := by
    intro t
    obtain ⟨p,_,z,k⟩ := t.inter x (ha i) (C.avoid_up _)
    exact k p (C.prefix_refl _) ⟨i,z⟩
  obtain ⟨p,u,y⟩ := h i
  exact ⟨⟨p,u,y.resolve_left fun b => no ⟨p,u,b⟩⟩,no⟩

theorem Free.no_baire {u : C.Functional} (h : C.Free u) (b : Bool) :
    ¬ C.Baire (fun _ X => C.answer u X = C.zero) b := by
  intro d
  obtain ⟨_,_,no⟩ := d.approx.disagree h C.zero
  exact no Iff.rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
