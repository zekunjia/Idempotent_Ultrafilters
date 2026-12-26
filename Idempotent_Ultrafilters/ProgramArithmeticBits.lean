module

public import Idempotent_Ultrafilters.ProgramArithmeticBuild

/-! # Numerical words with the low bit at the head -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

def parity : PRCode 1 := .prec .zero (bar.at1 (.get 1))
def half : PRCode 1 := .prec .zero (add.at2 (.get 1) (parity.at1 (.get 0)))

def bits : Cells where
  push := succ.at1 (add.at2 (add.at2 (.get 1) (.get 1)) (.get 0))
  head := parity.at1 pred
  tail := half.at1 pred

def len := bits.length
def bit := bits.read

namespace Model

variable {A : Type} (M : Model A)

def parity := M.unary PRCode.parity
def half := M.unary PRCode.half
def len := M.unary PRCode.len
def bit := M.binary PRCode.bit

theorem parity_zero : M.parity M.zero = M.zero :=
  (M.run_prec_zero .zero (PRCode.bar.at1 (.get 1)) Fin.elim0).trans (M.run_zero _)

theorem half_zero : M.half M.zero = M.zero :=
  (M.run_prec_zero .zero (add.at2 (.get 1) (PRCode.parity.at1 (.get 0))) Fin.elim0).trans
    (M.run_zero _)

theorem parity_succ (x : A) : M.parity (M.succ x) = M.bar (M.parity x) := by
  refine (M.run_prec_succ .zero (PRCode.bar.at1 (.get 1)) x Fin.elim0).trans ?_
  rw [M.run_at1,M.run_get]; rfl

theorem half_succ (x : A) : M.half (M.succ x) = M.plus (M.half x) (M.parity x) := by
  refine (M.run_prec_succ .zero (add.at2 (.get 1) (PRCode.parity.at1 (.get 0))) x Fin.elim0).trans ?_
  rw [M.run_at2,M.run_at1,M.run_get,M.run_get]; rfl

theorem bit_push (b x : A) : M.push bits b x = M.succ (M.plus (M.plus x x) b) := by
  unfold push bits binary
  rw [M.run_at1,M.unary_succ,M.run_at2,M.run_at2,M.run_get,M.run_get]; rfl

theorem bit_head (x : A) : M.head bits x = M.parity (M.previous x) := by
  unfold head bits unary
  rw [M.run_at1]; rfl

theorem bit_tail (x : A) : M.tail bits x = M.half (M.previous x) := by
  unfold tail bits unary
  rw [M.run_at1]; rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic)
include h

theorem small_cases {x : A} (d : M.Le x M.one) : x = M.zero ∨ x = M.one :=
  (h.split d).imp_left ((h.le_zero_iff _).mp)

theorem bar_one : M.bar M.one = M.zero := (h.bar_iff _).mpr h.one_ne_zero

theorem bar_twice {x : A} (d : M.Le x M.one) : M.bar (M.bar x) = x := by
  rcases h.small_cases d with rfl|rfl <;> simp only [M.bar_zero,h.bar_one]

theorem parity_bound (x : A) : M.Le (M.parity x) M.one := by
  by_cases e : x = M.zero
  · rw [e,M.parity_zero]; exact h.zero_le _
  rw [← h.succ_previous e,M.parity_succ]
  exact h.bar_bound _

theorem halve (x : A) : M.plus (M.plus (M.half x) (M.half x)) (M.parity x) = x := by
  have a := Computed.unary (M := M) PRCode.half .id
  refine h.induct (P := fun i => M.plus (M.plus (M.half i) (M.half i)) (M.parity i) = i)
    (((a.plus a).plus (Computed.unary PRCode.parity .id)).eq .id) ?_ ?_ x
  · rw [M.half_zero,M.parity_zero,M.plus_zero,M.plus_zero]
  intro i ih
  rw [M.half_succ,M.parity_succ]
  rcases h.small_cases (h.parity_bound i) with e|e
  · rw [e,M.plus_zero] at ih
    rw [e,M.plus_zero,M.bar_zero,one,M.plus_succ,M.plus_zero,ih]
  rw [e,one,M.plus_succ,M.plus_zero] at ih
  rw [e,h.bar_one,M.plus_zero,one,M.plus_succ,M.plus_zero,M.plus_succ,h.succ_plus,ih]

theorem double (x : A) : M.half (M.plus x x) = x ∧ M.parity (M.plus x x) = M.zero := by
  have d := Computed.plus (M := M) .id .id
  refine h.induct (P := fun i => M.half (M.plus i i) = i ∧ M.parity (M.plus i i) = M.zero)
    (((d.unary PRCode.half).eq .id).and ((d.unary PRCode.parity).eq (.const _))) ?_ ?_ x
  · rw [M.plus_zero,M.half_zero,M.parity_zero]; exact ⟨rfl,rfl⟩
  intro i ih
  rw [M.plus_succ,h.succ_plus,M.half_succ,M.half_succ,M.parity_succ,M.parity_succ,M.parity_succ,ih.1,ih.2,
    M.plus_zero,M.bar_zero,h.bar_one,one,M.plus_succ,M.plus_zero]
  exact ⟨rfl,rfl⟩


theorem doubled_bit (x : A) {b : A} (hb : M.Le b M.one) :
    M.half (M.plus (M.plus x x) b) = x ∧ M.parity (M.plus (M.plus x x) b) = b := by
  obtain ⟨a,d⟩ := h.double x
  rcases h.small_cases hb with rfl|rfl
  · rw [M.plus_zero]; exact ⟨a,d⟩
  rw [one,M.plus_succ,M.plus_zero,M.half_succ,M.parity_succ,a,d,M.plus_zero,M.bar_zero]
  exact ⟨rfl,rfl⟩

theorem bit_lists : M.Lists bits (fun i => M.Le i M.one) where
  head_zero := by rw [M.bit_head,M.prev_zero,M.parity_zero]
  tail_zero := by rw [M.bit_tail,M.prev_zero,M.half_zero]
  output x := by rw [M.bit_head]; exact h.parity_bound _
  head_push e x := by
    rw [M.bit_head,M.bit_push,M.prev_succ]; exact (h.doubled_bit x e).2
  tail_push e x := by
    rw [M.bit_tail,M.bit_push,M.prev_succ]; exact (h.doubled_bit x e).1
  nonempty _ _ := by rw [M.bit_push]; exact h.nonzero _
  peel e := by rw [M.bit_head,M.bit_tail,M.bit_push,h.halve,h.succ_previous e]
  descends {x} e := by
    rw [M.bit_tail,← h.succ_previous e,M.prev_succ,h.lt_succ_iff]
    have b : M.Le (M.half (M.previous x))
        (M.plus (M.plus (M.half (M.previous x)) (M.half (M.previous x))) (M.parity (M.previous x))) :=
      h.trans (h.le_plus ..) (h.le_plus ..)
    rwa [h.halve] at b

theorem empty_length : M.len M.zero = M.zero := h.bit_lists.length_zero h

theorem bit_bound (x y : A) : M.Le (M.bit x y) M.one := by
  change M.Le (M.read bits x y) M.one
  rw [M.read_eq]; exact h.bit_lists.output _

end Arithmetic
end Model
end Idempotent_Ultrafilters.Higher.PRCode
