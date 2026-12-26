module

public import Idempotent_Ultrafilters.LambdaRegister
public import Idempotent_Ultrafilters.LambdaIteration

/-! # Least witnesses for numerical relations in a frame

Only the graph is refined. No function choosing a witness for each
numerical argument is postulated or extracted by a choice principle.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

def Ternary (C : Frame indexed) (P : C.Num → C.Num → C.Num → Prop) :=
  Numeric C [N,N,N] fun v => P v.1.1.2 v.1.2 v.2

variable {C : Frame indexed} {Γ : Ctx} {P : C.Num → C.Num → C.Num → Prop}

theorem Ternary.on (d : Ternary C P) {x y z : Args C Γ → C.Num}
    (a : Poly C Γ x) (b : Poly C Γ y) (c : Poly C Γ z) :
    Numeric C Γ fun v => P (x v) (y v) (z v) := by
  unfold Ternary at d
  apply d.pre (Δ := Γ) (fun v => ((((),x v),y v),z v))
  intro t v
  cases v with
  | zero => exact c
  | succ v =>
    cases v with
    | zero => exact b
    | succ v =>
      cases v with
      | zero => exact a
      | succ v => nomatch v

theorem Ternary.refine_total (hu : C.Projects)
    (d : Ternary C P) (tot : ∀ i x, ∃ y, P i x y) :
    ∃ Q, Ternary C Q ∧ (∀ i x, ∃! y, Q i x y) ∧ ∀ i x y, Q i x y → P i x y := by
  let Q (i x y : C.Num) := P i x y ∧ ∀ z, P i x z → C.LE y z
  have dq : Ternary C Q := by
    unfold Ternary Q
    apply Numeric.and d
    apply Numeric.all hu
    exact (d.on Poly.last.wk.wk.wk Poly.last.wk.wk Poly.last).imp
      (Poly.last.wk.le Poly.last)
  refine ⟨Q,dq,?_,fun _ _ _ h => h.1⟩
  intro i x
  let below (n : C.Num) := ∃ y, C.LE y n ∧ P i x y
  have e : Numeric C [N] fun v => below v.2 := by
    unfold below
    apply Numeric.ex hu
    exact (Poly.last.le Poly.last.wk).and (d.on (.const i) (.const x) Poly.last)
  have g : Numeric C [N] fun _ => ∃ y, Q i x y := by
    apply Numeric.ex hu
    exact dq.on (.const i) (.const x) Poly.last
  have least : ∀ n, below n → ∃ y, Q i x y := by
    apply Numeric.induct (P := fun n => below n → ∃ y, Q i x y) (e.imp g)
    · rintro ⟨y,le,h⟩
      exact ⟨C.zero,le.zero ▸ h,fun z _ => C.zero_le z⟩
    · rintro n ih ⟨y,le,h⟩
      by_cases old : below n
      · exact ih old
      have eq := (C.le_succ_split y n le).resolve_left fun b => old ⟨y,b,h⟩
      refine ⟨C.succ n,eq ▸ h,fun z hz => (C.succ_le _ _).mpr ?_⟩
      exact fun b => old ⟨z,b,hz⟩
  obtain ⟨n,p⟩ := tot i x
  obtain ⟨y,a⟩ := least n ⟨n,LE.refl n,p⟩
  exact ⟨y,a,fun z b => (b.2 y a.1).antisymm (a.2 z b.1)⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
