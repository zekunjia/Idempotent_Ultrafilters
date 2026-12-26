module

public import Idempotent_Ultrafilters.LambdaBareExtend

/-! # Meeting an internal sequence of open dense sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

variable [C.Selects]

namespace Chain.Requirements

variable {A : C.Num → C.Num → Prop}

theorem meet (d : C.Requirements A) (p : C.Num) :
    ∃ x : Elem C R, C.Binary x ∧ C.Fits p x ∧ C.Meets A x := by
  let g := C.loop p (step C A)
  have hg : Poly C [N] fun v => g v.2 :=
    Poly.loop (f := fun _ => step C A) (.const _) (d.step_poly Poly.last.wk Poly.last) Poly.last
  have start : g C.zero = p := C.loop_zero ..
  have spec (i : C.Num) :
      C.Grows (g i) (g (C.succ i)) ∧ C.Lt i (C.fst (g (C.succ i))) ∧ A i (g (C.succ i)) := by
    have e : g (C.succ i) = step C A i (g i) :=
      C.loop_succ _ (f := step C A) (d.step_poly Poly.last.wk Poly.last) _
    rw [e]
    exact d.step_spec _ _
  have mono {i j} (e : C.Le i j) : C.Grows (g i) (g j) := by
    obtain ⟨k,rfl⟩ := e
    refine Checkable.induct (P := fun k => C.Grows (g i) (g (C.plus i k)))
      ((Poly.const _).grows (Poly.comp (f := g) hg ((Poly.const i).plus Poly.last))) ?_ ?_ k
    · rw [C.plus_zero]; exact C.grows_refl _
    intro n h
    rw [C.plus_succ]
    exact h.trans (spec _).1
  let read := fun i => C.digit (g (C.succ i)) i
  have hr : Poly C [N] fun v => read v.2 :=
    (Poly.comp (f := g) hg Poly.last.succ).digit Poly.last
  let x := C.tab read
  have ev (i : C.Num) : apply C x i = C.digit (g (C.succ i)) i := Poly.eval (u := read) hr i
  have fit (n : C.Num) : C.Fits (g n) x := by
    intro i hi
    rw [ev]
    rcases C.le_total n (C.succ i) with a|a
    · exact (mono a).2 _ hi
    exact ((mono a).2 _ (spec _).2.1).symm
  refine ⟨x,?_,start ▸ fit C.zero,fun i => ⟨_,fit (C.succ i),(spec i).2.2⟩⟩
  intro i
  rw [ev]
  exact C.binary_indicator _

end Chain.Requirements

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
