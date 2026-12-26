module

public import Idempotent_Ultrafilters.LambdaFixedStable
public import Idempotent_Ultrafilters.LambdaStageLaws

/-! # Uniform sampling at the length of the program -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block

open Internal.Truth (Program Expr)
open Internal.Jump.Prefix Encodable Denumerable

variable {C : Frame}

variable {t : C.Real} {B Y : C.Num → Prop} {i : C.Num} {b : Block}

def sample (b : Block) (t : C.Real) (i z : C.Num) :=
  C.column t (b.len i) (b.start i z)

theorem sample_test (b : Block) (t : C.Real) {Γ : Ctx} {f g : Args C Γ → C.Num}
    (a : Poly C Γ f) (d : Poly C Γ g) : Numeric C Γ fun e => b.sample t (f e) (g e) :=
  Numeric.column t (a.unary b.size_pr) ((a.binary b.put_pr (.const C.zero)).pair d)

theorem StableAt.sample_iff (h : StableAt b t i Y) (z : C.Num) : b.sample t i z ↔ Y z :=
  h _ (.refl _) C.zero z

theorem StableAt.self (h : StableAt b t i Y) : StableAt b t i (b.sample t i) :=
  fun s hs l z => (h s hs l z).trans (h.sample_iff z).symm

theorem stable_test (hu : C.Projects) (b : Block) (t : C.Real) :
    Numeric C [N] fun e => b.StableAt t e.2 (b.sample t e.2) := by
  unfold StableAt
  apply Numeric.all hu
  apply Numeric.imp ((Poly.last.wk.unary b.size_pr).le Poly.last)
  apply Numeric.all hu
  apply Numeric.all hu
  exact (Numeric.column t Poly.last.wk.wk
    ((Poly.last.wk.wk.wk.binary b.put_pr Poly.last.wk).pair Poly.last)).iff
      (b.sample_test t Poly.last.wk.wk.wk Poly.last)

theorem base (h : C.Ranked B t) (p q : Expr) : StableAt (stages p q) t C.zero (C.run B B q) := by
  intro s hs l z
  rw [stages_len_zero] at hs
  rw [stages_loc_zero]
  exact fixed_stable h _ _ _ hs l z

theorem next (h : C.Ranked B t) (p q : Expr) (a : StableAt (stages p q) t i Y) :
    StableAt (stages p q) t (C.succ i) (C.run B Y p) := by
  intro s hs l z
  rw [stages_len_succ] at hs
  rw [stages_loc_succ]
  exact a.fill h p s hs l z

theorem stable (hu : C.Projects) (h : C.Ranked B t) (p q : Expr) :
    ∀ j, StableAt (stages p q) t j ((stages p q).sample t j) :=
  Numeric.induct (P := fun j => StableAt (stages p q) t j ((stages p q).sample t j))
    (stable_test hu _ _) (base h p q).self (fun _ a => (next h p q a).self)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block
