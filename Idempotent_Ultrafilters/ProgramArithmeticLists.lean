module

public import Idempotent_Ultrafilters.ProgramArithmeticFind

/-! # Finite lists over a numerical alphabet

The alphabet may be unrestricted or consist only of bits. Zero is the
empty list; decoding outside the list returns zero.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

structure Cells where
  push : PRCode 2
  head : PRCode 1
  tail : PRCode 1

def Cells.skip (L : Cells) : PRCode 2 := byRight (.get 0) (L.tail.at1 (.get 1))
def Cells.read (L : Cells) : PRCode 2 := L.head.at1 L.skip
def Cells.length (L : Cells) : PRCode 1 := (find L.skip).at2 (.get 0) (.get 0)

namespace Model

variable {A : Type} (M : Model A) (L : Cells)

def push := M.binary L.push
def head := M.unary L.head
def tail := M.unary L.tail
def skip := M.binary L.skip
def read := M.binary L.read
def length := M.unary L.length

structure Lists (good : A → Prop) : Prop where
  head_zero : M.head L M.zero = M.zero
  tail_zero : M.tail L M.zero = M.zero
  output : ∀ x, good (M.head L x)
  head_push : ∀ {b}, good b → ∀ x, M.head L (M.push L b x) = b
  tail_push : ∀ {b}, good b → ∀ x, M.tail L (M.push L b x) = x
  nonempty : ∀ {b}, good b → ∀ x, M.push L b x ≠ M.zero
  peel : ∀ {x}, x ≠ M.zero → M.push L (M.head L x) (M.tail L x) = x
  descends : ∀ {x}, x ≠ M.zero → M.Lt (M.tail L x) x

theorem skip_zero (x : A) : M.skip L x M.zero = x :=
  (M.byRight_zero ..).trans (M.run_get 0 _)

theorem skip_succ (x i : A) : M.skip L x (M.succ i) = M.tail L (M.skip L x i) := by
  unfold skip Cells.skip
  rw [M.byRight_succ,ternary,M.run_at1,M.run_get]
  rfl

theorem read_eq (x i : A) : M.read L x i = M.head L (M.skip L x i) := by
  unfold read binary Cells.read
  rw [M.run_at1]; rfl

theorem length_eq (x : A) : M.length L x = M.find L.skip x x := by
  unfold length unary Cells.length
  rw [M.run_at2,M.run_get]; rfl

namespace Arithmetic

variable {M L} (h : M.Arithmetic) {x y : A}
include h

theorem le_prev (e : M.Lt x y) : M.Le x (M.previous y) := by
  have a : y ≠ M.zero := fun d => e (d.symm ▸ h.zero_le _)
  rw [← h.succ_le_succ,h.succ_previous a,h.succ_le]
  exact e

theorem prev_mono (e : M.Le x y) : M.Le (M.previous x) (M.previous y) := by
  by_cases a : x = y
  · rw [a]; exact h.le_self _
  exact h.trans (h.prev_bound _) (h.le_prev (h.lt_of_ne e a))

theorem skip_add (L : Cells) (x i j : A) :
    M.skip L x (M.plus i j) = M.skip L (M.skip L x i) j := by
  refine h.induct (P := fun n => M.skip L x (M.plus i n) = M.skip L (M.skip L x i) n)
    ((Computed.binary L.skip (.const _) ((Computed.const _).plus .id)).eq
      (Computed.binary L.skip (.const _) .id)) ?_ ?_ j
  · rw [M.plus_zero,M.skip_zero]
  intro n ih
  rw [M.plus_succ,M.skip_succ,ih,M.skip_succ]

theorem skip_tail (L : Cells) (x i : A) :
    M.skip L x (M.succ i) = M.skip L (M.tail L x) i := by
  rw [← h.zero_plus i,← h.succ_plus,h.skip_add,M.skip_succ,M.skip_zero,h.zero_plus]

end Arithmetic

namespace Lists

variable {M L} {good : A → Prop} (l : M.Lists L good) (h : M.Arithmetic) {x i : A}
include l h

theorem empty (i : A) : M.skip L M.zero i = M.zero := by
  refine h.induct (P := fun n => M.skip L M.zero n = M.zero)
    ((Computed.binary L.skip (.const _) .id).eq (.const _)) (M.skip_zero ..) ?_ i
  intro n ih
  rw [M.skip_succ,ih,l.tail_zero]

theorem smaller (x i : A) : M.Le (M.skip L x i) (M.minus x i) := by
  refine h.induct (P := fun n => M.Le (M.skip L x n) (M.minus x n))
    ((Computed.binary L.skip (.const _) .id).le ((Computed.const _).minus .id)) ?_ ?_ i
  · rw [M.skip_zero,M.minus_zero]; exact h.le_self _
  intro n ih
  rw [M.skip_succ,M.minus_succ]
  by_cases e : M.skip L x n = M.zero
  · rw [e,l.tail_zero]; exact h.zero_le _
  exact h.le_prev (h.lt_of_lt_of_le (l.descends e) ih)

theorem end_of_list (x : A) : M.skip L x (M.length L x) = M.zero := by
  rw [M.length_eq]
  apply h.find_hit
  have a := l.smaller h x x
  rw [h.minus_self,h.le_zero_iff] at a
  exact a

theorem at_end (x i : A) : M.skip L x i = M.zero ↔ M.Le (M.length L x) i := by
  refine ⟨fun e => ?_,fun e => ?_⟩
  · rw [M.length_eq]; exact h.find_le (p := L.skip) e _
  obtain ⟨a,rfl⟩ := (h.le_iff ..).mp e
  rw [h.skip_add,l.end_of_list h,l.empty h]

theorem length_zero : M.length L M.zero = M.zero :=
  (h.le_zero_iff _).mp ((l.at_end h ..).mp (M.skip_zero ..))

theorem length_iff (x : A) : M.length L x = M.zero ↔ x = M.zero := by
  rw [← h.le_zero_iff,← l.at_end h,M.skip_zero]

theorem outside (a : M.Le (M.length L x) i) : M.read L x i = M.zero := by
  rw [M.read_eq,(l.at_end h ..).mpr a,l.head_zero]

theorem length_push {b : A} (a : good b) (x : A) :
    M.length L (M.push L b x) = M.succ (M.length L x) := by
  have comp (j : A) : M.Le (M.length L (M.push L b x)) (M.succ j) ↔ M.Le (M.length L x) j := by
    rw [← l.at_end h,← l.at_end h,h.skip_tail,l.tail_push a]
  apply h.antisymm ((comp _).mpr (h.le_self _))
  have e : M.length L (M.push L b x) ≠ M.zero :=
    fun e => l.nonempty a x ((l.length_iff h _).mp e)
  rw [← h.succ_previous e,h.succ_le_succ,← comp,h.succ_previous e]
  exact h.le_self _

theorem read_push {b : A} (a : good b) (x i : A) :
    M.read L (M.push L b x) (M.succ i) = M.read L x i := by
  rw [M.read_eq,M.read_eq,h.skip_tail,l.tail_push a]

end Lists
end Model
end Idempotent_Ultrafilters.Higher.PRCode
