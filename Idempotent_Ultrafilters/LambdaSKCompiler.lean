module

public import Idempotent_Ultrafilters.LambdaSKForm
public import Idempotent_Ultrafilters.LambdaSKSoundLegal
public import Idempotent_Ultrafilters.LambdaConverted

/-! # Admission and interpretation of compiled proofs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.SK

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

theorem at_advance : Correspond (SK.advance (Γ := Γ)) Lambda.advance := by
  intro τ v
  cases v with
  | zero => exact .refl (.app .suc (.var _))
  | succ v => exact .refl (.var _)

theorem at_choose (s : Ty) : Correspond (Lambda.choose (Γ := Γ) s) (Lambda.choose s) := by
  intro τ v
  match v with
  | .zero => exact .refl (.app (.var _) (.var _))
  | .succ .zero | .succ (.succ _) => exact .refl (.var _)

noncomputable def compiler : Translation where
  form := translate
  term := code
  fit := code_fit
  legal := translate_legal
  qf := translate_qf
  bot := rfl
  imp _ _ := rfl
  and _ _ := rfl
  all _ := rfl
  ex _ := rfl
  eq _ _ := rfl
  zero := rfl
  succ _ := rfl
  wk p := Correspond.form (r := fun v => .var (.succ v))
    (s := fun v => .var (.succ v)) (fun _ => .refl (.var _)) p
  inst p x := Correspond.form (single x) p
  advance := Correspond.form at_advance
  choice p := .imp (.all (.ex (translate_legal _))) (.ex (.all (Correspond.form (at_choose R) p)))
  equal x y := translate_equal x y (.refl (code_fit _)) (.refl (code_fit _))
  defining := defining

theorem compile {p : Form Γ} {H : List (Form Γ)} (d : Bare H p) :
    Derive (H.map translate) (translate p) := compiler.transfer d

theorem converted {p : Form Γ} (h : p.Unindexed) : Bare [] ((translate p).iff p) := by
  induction p with
  | bot => exact .conj (.intro first) (.intro first)
  | eq x y => exact (code_meaning x h.1).testIff (code_meaning y h.2)
  | imp _ _ ih jh => exact (ih h.1).impIff (jh h.2)
  | and _ _ ih jh => exact (ih h.1).andIff (jh h.2)
  | all _ _ ih => exact (ih h).allIff
  | ex _ _ ih => exact Proof.exIff (ih h)

theorem conserves {p : Form Γ} (h : p.Unindexed) :
    Derive [] (translate p) ↔ Bare [] p :=
  ⟨fun d => .mp (converted h).left d.toBare,fun d => compile d⟩

end Idempotent_Ultrafilters.Higher.Lambda.SK
