module

public import Idempotent_Ultrafilters.LambdaUniformRank
public import Idempotent_Ultrafilters.LambdaDefPR
public import Idempotent_Ultrafilters.LambdaOpRows
public import Idempotent_Ultrafilters.LambdaJoinedSplit

/-! # Changing the base of a single ranked table -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Internal.Jump.Prefix
open Internal.Truth (Expr)

variable {C : Frame} {A D : C.Num → Prop} {t : C.Real}

theorem Ranked.change (h : C.Ranked A t) (hu : C.Projects) (q : Expr)
    (hq : ∀ z, C.run A A q z ↔ D (C.right z)) : ∃ v, C.Ranked D v := by
  obtain ⟨p,hp⟩ := C.jump_expression (DefFn.primrec C) step
  obtain ⟨Y,y,b,g⟩ := h.iterate hu p q
  obtain ⟨v,rfl⟩ := y.columns
  exact ⟨v,fun z => (b z).trans (hq z),fun i z => (g i z).trans (hp _ _ z)⟩

theorem Ranked.project (hu : C.Projects) (B X : C.Real)
    (h : ∃ v, C.Ranked (C.joined B X) v) :
    ∃ v, C.Ranked (fun i => C.read X i = C.zero) v := by
  obtain ⟨v,a⟩ := h
  apply a.change hu (.probe (.pair (.num 1) (.right .arg)))
  intro z
  simp [run,joined,C.numeral_succ 0,C.succ_ne_zero]

theorem Ranked.flip (hu : C.Projects) (B X Y : C.Real)
    (e : ∀ i, C.read X i = C.zero ↔ C.read Y i ≠ C.zero)
    (h : ∃ v, C.Ranked (C.joined B X) v) : ∃ v, C.Ranked (C.joined B Y) v := by
  obtain ⟨v,a⟩ := h
  apply a.change hu (.switched (.right .arg))
  intro z
  by_cases k : C.left (C.right z) = C.zero <;> simp [run,joined,k,e]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
