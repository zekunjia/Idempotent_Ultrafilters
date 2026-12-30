module

public import Idempotent_Ultrafilters.ProgramArithmeticProduct

/-! # Triangular starts and bounded diagonal search in arithmetic models -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

def diagStart : PRCode 1 := .prec .zero (add.at2 (.get 1) (succ.at1 (.get 0)))

def diagScan : PRCode 2 :=
  let a : PRCode 3 := succ.at1 (.get 1)
  byRight .zero (choose.at3 (sub.at2 (diagStart.at1 a) (.get 2)) a (.get 1))

def diagLevel : PRCode 1 := diagScan.at2 (.get 0) (.get 0)

namespace Model

variable {A : Type} (M : Model A)

def diagStart := M.unary PRCode.diagStart
def diagScan := M.binary PRCode.diagScan
def diagLevel := M.unary PRCode.diagLevel

theorem diagStart_zero : M.diagStart M.zero = M.zero :=
  (M.run_prec_zero .zero (add.at2 (.get 1) (PRCode.succ.at1 (.get 0))) Fin.elim0).trans (M.run_zero _)

theorem diagStart_succ (n : A) :
    M.diagStart (M.succ n) = M.plus (M.diagStart n) (M.succ n) := by
  refine (M.run_prec_succ .zero (add.at2 (.get 1) (PRCode.succ.at1 (.get 0))) n Fin.elim0).trans ?_
  rw [M.run_at2,M.run_get,M.run_at1,M.run_get,M.unary_succ]
  rfl

theorem diagLevel_scan (x : A) : M.diagLevel x = M.diagScan x x := by
  unfold diagLevel unary PRCode.diagLevel
  rw [M.run_at2,M.run_get]
  rfl

theorem diagScan_zero (x : A) : M.diagScan x M.zero = M.zero :=
  (M.byRight_zero ..).trans (M.run_zero _)

theorem diagScan_succ (x n : A) :
    M.diagScan x (M.succ n) =
      M.branch (M.minus (M.diagStart (M.succ (M.diagScan x n))) x)
        (M.succ (M.diagScan x n)) (M.diagScan x n) := by
  unfold diagScan PRCode.diagScan
  dsimp only
  rw [M.byRight_succ,ternary,M.run_at3,M.run_at2,M.run_at1,M.run_at1,M.run_get,
    M.run_get,M.unary_succ]
  rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic)
include h

theorem diagStart_double (n : A) :
    M.plus (M.diagStart n) (M.diagStart n) = M.times n (M.succ n) := by
  have t : M.Computed M.diagStart := Computed.unary PRCode.diagStart .id
  refine h.induct (P := fun i => M.plus (M.diagStart i) (M.diagStart i) = M.times i (M.succ i))
    ((t.plus t).eq (Computed.id.times Computed.id.succ)) ?_ ?_ n
  · rw [M.diagStart_zero,M.plus_zero,h.zero_times]
  intro i ih
  rw [M.diagStart_succ,← h.plus_assoc,h.plus_assoc _ _ (M.diagStart i),
    h.plus_comm (M.succ i) (M.diagStart i),← h.plus_assoc,ih,
    M.times_succ (M.succ i) (M.succ i),h.succ_times i (M.succ i)]

theorem diagStart_lower (n : A) : M.Le n (M.diagStart n) := by
  by_cases e : n = M.zero
  · rw [e]; exact h.zero_le _
  rw [← h.succ_previous e,M.diagStart_succ]
  exact h.le_plus_right ..

theorem diagStart_mono {x y : A} (e : M.Le x y) : M.Le (M.diagStart x) (M.diagStart y) := by
  obtain ⟨n,rfl⟩ := (h.le_iff ..).mp e
  refine h.induct (P := fun i => M.Le (M.diagStart x) (M.diagStart (M.plus x i)))
    ((Computed.const _).le (Computed.unary PRCode.diagStart ((Computed.const x).plus .id))) ?_ ?_ n
  · rw [M.plus_zero]; exact h.le_self _
  intro i ih
  rw [M.plus_succ,M.diagStart_succ]
  exact h.trans ih (h.le_plus ..)

theorem diagScan_bounds (x n : A) :
    M.Le (M.diagStart (M.diagScan x n)) x ∧
    (M.diagScan x n = n ∨ M.Lt x (M.diagStart (M.succ (M.diagScan x n)))) := by
  have r : M.Computed (M.diagScan x) := Computed.binary PRCode.diagScan (.const x) .id
  refine h.induct (P := fun i => M.Le (M.diagStart (M.diagScan x i)) x ∧
    (M.diagScan x i = i ∨ M.Lt x (M.diagStart (M.succ (M.diagScan x i)))))
    (((r.unary PRCode.diagStart).le (.const _)).and ((r.eq .id).or ((Computed.const _).lt
      (r.succ.unary PRCode.diagStart)))) ?_ ?_ n
  · rw [M.diagScan_zero,M.diagStart_zero]; exact ⟨h.zero_le _,.inl rfl⟩
  intro i ih
  rw [M.diagScan_succ]
  by_cases e : M.Le (M.diagStart (M.succ (M.diagScan x i))) x
  · rw [show M.minus _ _ = M.zero from e,M.branch_zero]
    exact ⟨e,.inl (congrArg _ (ih.2.resolve_right fun d => d e))⟩
  rw [h.branch_ne e]
  exact ⟨ih.1,.inr e⟩

theorem diagLevel_bounds (x : A) :
    M.Le (M.diagStart (M.diagLevel x)) x ∧
    M.Lt x (M.diagStart (M.succ (M.diagLevel x))) := by
  rw [M.diagLevel_scan]
  obtain ⟨a,b|b⟩ := h.diagScan_bounds x x
  · exact ⟨a,by rw [b]; exact h.lt_of_lt_of_le (h.lt_succ _) (h.diagStart_lower _)⟩
  exact ⟨a,b⟩

theorem diagLevel_unique {x k : A} (a : M.Le (M.diagStart k) x)
    (b : M.Lt x (M.diagStart (M.succ k))) : M.diagLevel x = k := by
  have aux {u v : A} (l : M.Le (M.diagStart u) x)
      (d : M.Lt x (M.diagStart (M.succ v))) : M.Le u v := by
    by_contra e
    exact d (h.trans (h.diagStart_mono ((h.succ_le ..).mpr e)) l)
  exact h.antisymm (aux (h.diagLevel_bounds x).1 b) (aux a (h.diagLevel_bounds x).2)

end Arithmetic
end Model

end Idempotent_Ultrafilters.Higher.PRCode
