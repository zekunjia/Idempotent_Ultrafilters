module

public import Idempotent_Ultrafilters.ProgramTraceTests
public import Idempotent_Ultrafilters.NumericalDiagonal

/-! # Interpreting numerical formulas on the program-generated real domain -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin

variable {A : Type} {M : Model A}

theorem Model.Computed.compose {f g : A → A} (h : M.Computed f) (k : M.Computed g) :
    M.Computed (fun i => f (g i)) := by
  induction h with
  | id => exact k
  | const => exact .const _
  | @apply n p v _ ih =>
    exact .apply p (f := fun j i => v j (g i)) ih

namespace Vocabulary

variable (V : Vocabulary) (M : Model A)

noncomputable abbrev numeric : Carrier where
  Num := A
  Real := {f : A → A // M.Computed f}
  Functional := Empty
  read f := f.val
  answer u := nomatch u
  zero := M.zero
  succ := M.succ
  unary h := M.unary (V.oneCode h)
  binary h := M.binary (V.twoCode h)

theorem numeric_impl : V.Implements (V.numeric M) M :=
  ⟨rfl,rfl,fun _ => rfl,fun _ => rfl⟩

variable {V M}

noncomputable abbrev WordOps.frame (k : V.WordOps) (a : M.Arithmetic) : Frame false where
  toCarrier := V.numeric M
  localRules _ := (V.numeric_impl M).base_tests k a
  fullRules := by simp
  succ_ne_zero := a.nonzero
  positive x := ((V.numeric_impl M).base_tests k a).positive x M.zero M.zero M.zero
  identity := ⟨⟨_,.id⟩,fun _ => rfl⟩
  constant x := ⟨⟨_,.const x⟩,fun _ => rfl⟩
  compose f g := ⟨⟨_,f.property.compose g.property⟩,fun _ => rfl⟩
  pointwise p f := ⟨⟨_,f.property.unary (V.oneCode p)⟩,fun _ => rfl⟩
  zip p f g := ⟨⟨_,f.property.binary (V.twoCode p) g.property⟩,fun _ => rfl⟩
  real_induction f := a.induct (.eq f.property (.const M.zero))

variable (V)

noncomputable def diagonal : Pure → PRCode 1
  | .var _ => .get 0
  | .zero => .zero
  | .succ p => succ.at1 (diagonal p)
  | .prim h p => (V.oneCode h).at1 (diagonal p)
  | .bin h p q => (V.twoCode h).at2 (diagonal p) (diagonal q)

theorem run_diagonal (M : Model A) (x : A) (p : Pure) :
    M.unary (V.diagonal p) x = (V.numeric M).calc (fun _ => x) p := by
  unfold Model.unary
  induction p with
  | var => exact M.run_get _ _
  | zero => exact M.run_zero _
  | succ _ ih => rw [diagonal,M.run_at1,M.unary_succ,ih]; rfl
  | prim _ _ ih => rw [diagonal,M.run_at1,ih]; rfl
  | bin _ _ _ ih jh => rw [diagonal,M.run_at2,ih,jh]; rfl

theorem std_diagonal (x : ℕ) (p : Pure) :
    standard.unary (V.diagonal p) x = p.val (fun _ => x) := by
  rw [V.run_diagonal]
  induction p with
  | var | zero => rfl
  | succ _ ih => simp only [Carrier.calc,Pure.val,ih]; rfl
  | prim h _ ih => simp only [Carrier.calc,Pure.val,ih]; exact congrFun (V.std_unary h) _
  | bin h _ _ ih jh =>
    simp only [Carrier.calc,Pure.val,ih,jh]
    exact congrFun (congrFun (V.std_binary h) _) _

end Vocabulary

end Idempotent_Ultrafilters.Higher.PRCode
