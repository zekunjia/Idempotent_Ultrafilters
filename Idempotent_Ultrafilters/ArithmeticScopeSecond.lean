module

public import Idempotent_Ultrafilters.SecondSentences

/-!
# The two-sorted iteration scheme, as a family of ordinary formulas

Numerical variable zero is the numerical argument. Set zero denotes the
preceding row, set one the original oracle. Number quantifiers and all the
primitive-recursive symbols of the language are allowed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Sentence

def Term.Within (n : ℕ) : Term → Prop
  | .var i => i < n
  | .zero => True
  | .succ p | .un _ p => p.Within n
  | .bin _ p q => p.Within n ∧ q.Within n

inductive Step : ℕ → Form → Prop where
  | eq {n p q} : Term.Within n p → Term.Within n q → Step n (.eq p q)
  | prev {n p} : Term.Within n p → Step n (.mem p 0)
  | base {n p} : Term.Within n p → Step n (.mem p 1)
  | neg {n p} : Step n p → Step n p.neg
  | both {n p q} : Step n p → Step n q → Step n (p.both q)
  | ex {n p} : Step (n+1) p → Step n p.ex

def rowBody (n : ℕ) : Form → Form
  | .mem t 0 => .mem (pair (.var n) t) 0
  | .neg p => .neg (rowBody n p)
  | .both p q => .both (rowBody n p) (rowBody n q)
  | .ex p => .ex (rowBody (n+1) p)
  | p => p

def iterate (p : Form) : Form :=
  let base := (Form.mem (pair .zero (.var 0)) 0).iff (.mem (.var 0) 1)
  let next := (Form.mem (pair (.succ (.var 1)) (.var 0)) 0).iff (rowBody 1 p)
  (base.all.both next.all.all).setEx.setAll

variable {S : System} {n : ℕ} {p : Form}

theorem Term.Within.extra {t : Term} (d : t.Within n) {v : List S.Num}
    (e : v.length = n) (r : S.Num) :
    t.eval S (v ++ [r]) = t.eval S v := by
  induction t with
  | var i =>
    simp only [Within] at d
    simp only [eval,List.getElem?_append_left (show i < v.length by omega)]
  | zero => rfl
  | succ _ ih => exact congrArg S.succ (ih d)
  | un h _ ih => exact congrArg (S.un h) (ih d)
  | bin h _ _ ih jh => exact congrArg₂ (S.bin h) (ih d.1) (jh d.2)

theorem Step.holds_rowBody (d : Step n p) (Y B : Set S.Num) {v : List S.Num}
    (e : v.length = n) (r : S.Num) :
    (rowBody n p).holds S (v ++ [r]) [Y,B] ↔
      p.holds S v [{z | S.pair r z ∈ Y},B] := by
  induction d generalizing v with
  | eq a b =>
    simp only [rowBody,Form.holds,a.extra e,b.extra e]
  | prev a =>
    simp only [rowBody,Form.holds,pair,Term.eval,a.extra e]
    rw [← e,List.getElem?_append_right (le_refl _),Nat.sub_self]
    rfl
  | base a =>
    simp only [rowBody,Form.holds,a.extra e]
    rfl
  | neg _ ih => exact not_congr (ih e)
  | both _ _ ih jh => exact and_congr (ih e) (jh e)
  | ex _ ih => exact exists_congr fun x => ih (v := x :: v) (by simp [e])

theorem holds_iterate (S : System) (d : Step 1 p) :
    (iterate p).holds S [] [] ↔
      ∀ B ∈ S.sets, ∃ Y ∈ S.sets, (∀ z, S.pair S.zero z ∈ Y ↔ z ∈ B) ∧
        ∀ r z, S.pair (S.succ r) z ∈ Y ↔ p.holds S [z] [{i | S.pair r i ∈ Y},B] := by
  simp only [iterate,Form.holds_setAll,Form.holds,Form.holds_all,Form.holds_iff]
  refine forall_congr' fun B => forall_congr' fun _ => exists_congr fun Y =>
    and_congr_right fun _ => and_congr Iff.rfl ?_
  exact forall_congr' fun r => forall_congr' fun z =>
    iff_congr Iff.rfl (d.holds_rowBody Y B (v := [z]) rfl r)

end Idempotent_Ultrafilters.Higher.Second
