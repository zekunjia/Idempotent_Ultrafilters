module

public import Idempotent_Ultrafilters.ProgramArithmeticProduct

/-! # The square interval of a number, computed by bounded scanning -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

def rootScan : PRCode 2 :=
  let a : PRCode 3 := succ.at1 (.get 1)
  byRight .zero (choose.at3 (sub.at2 (mul.at2 a a) (.get 2)) a (.get 1))

def root : PRCode 1 := rootScan.at2 (.get 0) (.get 0)

namespace Model

variable {A : Type} (M : Model A)

def scan := M.binary rootScan
def root := M.unary PRCode.root

theorem root_scan (x : A) : M.root x = M.scan x x := by
  unfold root unary PRCode.root
  rw [M.run_at2,M.run_get]; rfl

theorem scan_zero (x : A) : M.scan x M.zero = M.zero :=
  (M.byRight_zero ..).trans (M.run_zero _)

theorem scan_succ (x i : A) :
    M.scan x (M.succ i) =
      M.branch (M.minus (M.times (M.succ (M.scan x i)) (M.succ (M.scan x i))) x)
        (M.succ (M.scan x i)) (M.scan x i) := by
  unfold scan rootScan
  dsimp only
  rw [M.byRight_succ,ternary,M.run_at3,M.run_at2,M.run_at2,M.run_at1,M.run_get,
    M.run_get,M.unary_succ]
  rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic)
include h

theorem scan_bounds (x n : A) :
    M.Le (M.times (M.scan x n) (M.scan x n)) x ∧
    (M.scan x n = n ∨ M.Lt x (M.times (M.succ (M.scan x n)) (M.succ (M.scan x n)))) := by
  have r : M.Computed (M.scan x) := Computed.binary rootScan (.const x) .id
  refine h.induct (P := fun i => M.Le (M.times (M.scan x i) (M.scan x i)) x ∧
    (M.scan x i = i ∨ M.Lt x (M.times (M.succ (M.scan x i)) (M.succ (M.scan x i)))))
    (((r.times r).le (.const _)).and ((r.eq .id).or ((Computed.const _).lt
      (r.succ.times r.succ)))) ?_ ?_ n
  · rw [M.scan_zero,M.times_zero]; exact ⟨h.zero_le _,.inl rfl⟩
  intro i ih
  rw [M.scan_succ]
  by_cases e : M.Le (M.times (M.succ (M.scan x i)) (M.succ (M.scan x i))) x
  · rw [show M.minus _ _ = M.zero from e,M.branch_zero]
    exact ⟨e,.inl (congrArg _ (ih.2.resolve_right fun d => d e))⟩
  rw [h.branch_ne e]
  exact ⟨ih.1,.inr e⟩

theorem root_bounds (x : A) :
    M.Le (M.times (M.root x) (M.root x)) x ∧
    M.Lt x (M.times (M.succ (M.root x)) (M.succ (M.root x))) := by
  rw [M.root_scan]
  obtain ⟨a,b|b⟩ := h.scan_bounds x x
  · exact ⟨a,by rw [b]; exact h.lt_square_succ x⟩
  exact ⟨a,b⟩

theorem root_unique {x k : A} (a : M.Le (M.times k k) x)
    (b : M.Lt x (M.times (M.succ k) (M.succ k))) : M.root x = k := by
  have aux {u v : A} (l : M.Le (M.times u u) x)
      (d : M.Lt x (M.times (M.succ v) (M.succ v))) : M.Le u v := by
    by_contra e
    exact d (h.trans (h.square_mono ((h.succ_le ..).mpr e)) l)
  exact h.antisymm (aux (h.root_bounds x).1 b) (aux a (h.root_bounds x).2)

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
