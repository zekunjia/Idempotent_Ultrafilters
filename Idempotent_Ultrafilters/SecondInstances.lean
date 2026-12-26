module

public import Idempotent_Ultrafilters.SecondAxioms

/-! # Semantic substitution for the two numerical schemes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

namespace Scheme

variable (S : System) {p : Form} (v : List S.Num) (w : List (Set S.Num))

theorem eval_change (t x : Term) (u : List S.Num) (a : S.Num) :
    (change x u.length t).eval S (a::(u ++ v)) =
      t.eval S (a::x.eval S (a::(u ++ v))::v) := by
  induction t with
  | var i =>
    match i with
    | 0 | 1 => rfl
    | i+2 =>
      simp only [change,slot,Term.eval]
      rw [Nat.add_right_comm i 1 u.length,Nat.add_comm i u.length]
      simp [List.getElem?_append_right]
  | zero => rfl
  | succ p ih => exact congrArg S.succ ih
  | un h p ih => exact congrArg (S.un h) ih
  | bin h p q ih jh => exact congrArg₂ (S.bin h) ih jh

theorem holds_useAt (m : Matrix p) (x : Term) (u : List S.Num)
    (r : List (Set S.Num)) (a : S.Num) :
    (useAt x u.length r.length p).holds S (a::(u ++ v)) (r ++ w) ↔
      p.holds S (a::x.eval S (a::(u ++ v))::v) w := by
  induction m with
  | eq s t => simp only [useAt,Form.holds,eval_change]
  | mem t i =>
    simp only [useAt,Form.holds,eval_change]
    rw [Nat.add_comm i]
    simp [List.getElem?_append_right]
  | neg _ ih => exact not_congr ih
  | both _ _ ih jh => exact and_congr ih jh

theorem holds_induction (m : Matrix p) :
    (induction p).holds S v w ↔
      (((∃ a, p.holds S (a::S.zero::v) w) ∧
        ∀ i, (∃ a, p.holds S (a::i::v) w) →
          ∃ a, p.holds S (a::S.succ i::v) w) →
        ∀ i, ∃ a, p.holds S (a::i::v) w) := by
  simp only [induction,Form.holds_imp,Form.holds,Form.holds_all]
  refine imp_congr (and_congr (exists_congr fun a => ?_)
    (forall_congr' fun i => imp_congr Iff.rfl (exists_congr fun a => ?_))) Iff.rfl
  · exact holds_useAt S v w m .zero [] [] a
  · exact holds_useAt S v w m (.succ (.var 1)) [i] [] a

theorem holds_delta {q : Form} (m : Matrix p) :
    (delta p q).holds S v w ↔
      ((∀ i, (∃ a, p.holds S (a::i::v) w) ↔ ¬ ∃ a, q.holds S (a::i::v) w) →
       ∃ X ∈ S.sets, ∀ i, i ∈ X ↔ ∃ a, p.holds S (a::i::v) w) := by
  simp only [delta,Form.holds_imp,Form.holds_iff,Form.holds,Form.holds_all]
  refine imp_congr Iff.rfl (exists_congr fun X => and_congr Iff.rfl
    (forall_congr' fun i => iff_congr Iff.rfl (exists_congr fun a => ?_)))
  exact holds_useAt S v w m (.var 1) [i] [X] a

end Scheme

end Idempotent_Ultrafilters.Higher.Second
