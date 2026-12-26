module

public import Idempotent_Ultrafilters.LevelSemantics

/-!
# Interpreting level syntax as first-order membership formulas

The translations preserve satisfaction for every domain, including
the empty domain. An atomic test with a missing argument translates
to a closed contradiction, so no nonempty tuple is needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible.Form

open ForcingName

universe u

variable {n : ℕ}

def ofFormula : {n : ℕ} → Formula n → Form
  | _, .mem i j => .mem i.val j.val
  | _, .eq i j => .eq i.val j.val
  | _, .neg φ => .neg (ofFormula φ)
  | _, .and φ ψ => .conj (ofFormula φ) (ofFormula ψ)
  | _, .ex φ => .ex (ofFormula φ)

def contradiction (n : ℕ) : Formula n := .ex (.and (.eq 0 0) (.neg (.eq 0 0)))

def toFormula : Form → (n : ℕ) → Formula n
  | .mem i j, n =>
    if e : i < n ∧ j < n then .mem ⟨i,e.1⟩ ⟨j,e.2⟩ else contradiction n
  | .eq i j, n =>
    if e : i < n ∧ j < n then .eq ⟨i,e.1⟩ ⟨j,e.2⟩ else contradiction n
  | .neg φ, n => .neg (toFormula φ n)
  | .conj φ ψ, n => .and (toFormula φ n) (toFormula ψ n)
  | .ex φ, n => .ex (toFormula φ (n+1))

variable (D : Set ZFSet.{u})

theorem cons_assignment (x : ZFSet.{u}) (e : Fin n → ZFSet.{u}) :
    List.ofFn (Fin.cons x e) = x :: List.ofFn e := by
  rw [List.ofFn_succ]
  simp

theorem holds_ofFormula (φ : Formula n) (e : Fin n → ZFSet.{u}) :
    (ofFormula φ).Holds D Eq (· ∈ ·) (List.ofFn e) ↔ φ.sat D e := by
  induction φ with
  | mem i j => simp [ofFormula,Holds,Formula.sat]
  | eq i j => simp [ofFormula,Holds,Formula.sat]; exact eq_comm
  | neg φ ih => exact not_congr (ih e)
  | and φ ψ ih jh => exact and_congr (ih e) (jh e)
  | ex φ ih =>
    rw [ofFormula,Holds,Formula.sat]
    exact exists_congr fun x => and_congr_right fun _ => by
      rw [← cons_assignment,ih]

theorem sat_toFormula (φ : Form) (e : Fin n → ZFSet.{u}) :
    (φ.toFormula n).sat D e ↔ φ.Holds D Eq (· ∈ ·) (List.ofFn e) := by
  induction φ generalizing n with
  | mem i j =>
    by_cases hi : i < n <;> by_cases hj : j < n <;>
      simp [toFormula,Holds,Formula.sat,hi,hj,contradiction]
  | eq i j =>
    by_cases hi : i < n <;> by_cases hj : j < n <;>
      simp [toFormula,Holds,Formula.sat,hi,hj,contradiction]
    exact eq_comm
  | neg φ ih => exact not_congr (ih e)
  | conj φ ψ ih jh => exact and_congr (ih e) (jh e)
  | ex φ ih =>
    rw [toFormula,Formula.sat,Holds]
    exact exists_congr fun x => and_congr_right fun _ => by
      rw [ih,cons_assignment]

theorem holds_iff_sat (φ : Form) (a : List ZFSet.{u}) :
    φ.Holds D Eq (· ∈ ·) a ↔ (φ.toFormula a.length).sat D a.get := by
  rw [sat_toFormula,List.ofFn_get]

theorem ofFormula_sat (φ : Formula n) (a : List ZFSet.{u}) (ha : a.length = n) :
    (ofFormula φ).Holds D Eq (· ∈ ·) a ↔ φ.sat D (fun i => a.get (Fin.cast ha.symm i)) := by
  subst n
  have t := holds_ofFormula D φ a.get
  rw [List.ofFn_get] at t
  exact t

end Idempotent_Ultrafilters.Constructible.Form
