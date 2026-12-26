module

public import Idempotent_Ultrafilters.ArithmeticModulusTree

/-! # A parameter-only upper envelope of all adaptive query positions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus

variable {Γ : Ctx} {α : Type} {n : ℕ}

def value (t : Code Γ) (γ : Env Γ) : ℕ := eval t.val γ

def larger (s t : Code Γ) : Code Γ :=
  ⟨.app (.app (.bin Primrec.nat_max) s.val) t.val, .bin Primrec.nat_max s.property t.property⟩

namespace Dialog

/-- A maximum over the complete binary tree, allowing arbitrary replies,
even to repeated queries. The maximum of the empty path defaults to zero. -/
def peak : {n : ℕ} → Dialog Γ α n → Code Γ
  | _, .leaf _ => ⟨.zero,.zero⟩
  | _, .ask i d => larger i (larger (d false).peak (d true).peak)

def route : {n : ℕ} → Dialog Γ α n → Env Γ → (Fin n → Bool) → List ℕ
  | _, .leaf _, _, _ => []
  | _, .ask i d, γ, a => value i γ :: (d (a 0)).route γ (fun j => a j.succ)

variable (γ : Env Γ)

theorem route_length (d : Dialog Γ α n) (a : Fin n → Bool) : (d.route γ a).length = n := by
  induction d with
  | leaf => rfl
  | ask i d ih => simp only [route,List.length_cons,ih]

theorem peak_ask (i : Code Γ) (d : Bool → Dialog Γ α n) :
    value (ask i d).peak γ =
      max (value i γ) (max (value (d false).peak γ) (value (d true).peak γ)) := rfl

theorem peak_child (i : Code Γ) (d : Bool → Dialog Γ α n) (b : Bool) :
    value (d b).peak γ ≤ value (ask i d).peak γ := by
  rw [peak_ask]
  cases b <;> omega

theorem route_le (d : Dialog Γ α n) (a : Fin n → Bool) :
    (d.route γ a).foldr max 0 ≤ value d.peak γ := by
  induction d with
  | leaf => exact le_rfl
  | ask i d ih =>
    rw [route,List.foldr_cons]
    apply max_le
    · rw [peak_ask]; exact le_max_left .. 
    · exact (ih (a 0) _).trans (peak_child γ i d (a 0))

theorem route_max (d : Dialog Γ α n) :
    ∃ a : Fin n → Bool, (d.route γ a).foldr max 0 = value d.peak γ := by
  induction d with
  | leaf => exact ⟨Fin.elim0,rfl⟩
  | ask i d ih =>
    rcases le_total (value (d false).peak γ) (value (d true).peak γ) with e|e
    · obtain ⟨a,ea⟩ := ih true
      refine ⟨Fin.cons true a,?_⟩
      simp only [route,Fin.cons_zero,Fin.cons_succ,List.foldr_cons,ea,peak_ask,max_eq_right e]
    · obtain ⟨a,ea⟩ := ih false
      refine ⟨Fin.cons false a,?_⟩
      simp only [route,Fin.cons_zero,Fin.cons_succ,List.foldr_cons,ea,peak_ask,max_eq_left e]

theorem run_congr (d : Dialog Γ α n) (x y : ℕ → ℕ)
    (eq : ∀ i < value d.peak γ + 1, x i = y i) : d.run γ x = d.run γ y := by
  induction d with
  | leaf => rfl
  | ask i d ih =>
    have root : x (eval i.val γ) = y (eval i.val γ) :=
      eq (value i γ) (by rw [peak_ask]; omega)
    rw [run,run,root]
    apply ih
    exact fun j hj => eq j (lt_of_lt_of_le hj (Nat.succ_le_succ (peak_child γ i d _)))

end Dialog

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Modulus
