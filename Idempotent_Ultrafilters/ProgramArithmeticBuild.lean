module

public import Idempotent_Ultrafilters.ProgramArithmeticLists

/-! # Construction of a list with prescribed entries and length -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

/-- Prepend entries in reverse order. The first argument pairs the data
parameter with the target length; the second is the recursion counter. -/
def Cells.fill (L : Cells) (p : PRCode 2) : PRCode 2 :=
  let a : PRCode 3 := .get 2
  let j := sub.at2 (right.at1 a) (succ.at1 (.get 0))
  byRight .zero (L.push.at2 (p.at2 (left.at1 a) j) (.get 1))

def Cells.build (L : Cells) (p : PRCode 2) : PRCode 2 :=
  (L.fill p).at2 pair (.get 1)

namespace Model

variable {A : Type} (M : Model A) (L : Cells) (p : PRCode 2)

def fill (a k : A) := M.binary (L.fill p) (M.pair a k)
def build := M.binary (L.build p)

theorem fill_zero (a k : A) : M.fill L p a k M.zero = M.zero :=
  (M.byRight_zero ..).trans (M.run_zero _)

theorem build_eq (a k : A) : M.build L p a k = M.fill L p a k k := by
  unfold build binary Cells.build
  rw [M.run_at2,M.run_get]; rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic) {i k : A}
include h

theorem fill_succ (a k n : A) : M.fill L p a k (M.succ n) =
    M.push L (M.binary p a (M.minus k (M.succ n))) (M.fill L p a k n) := by
  unfold fill Cells.fill
  dsimp only
  rw [M.byRight_succ,ternary,M.run_at2,M.run_at2,M.run_at1,M.run_at2,M.run_at1,M.run_at1,
    M.run_get,M.run_get,M.run_get,M.unary_succ]
  change M.push L (M.binary p (M.left (M.pair a k)) (M.minus (M.right (M.pair a k))
    (M.succ n))) (M.fill L p a k n) = _
  rw [h.left_pair,h.right_pair]
  rfl

theorem difference_succ (e : M.Lt i k) : M.minus k i = M.succ (M.minus k (M.succ i)) := by
  rw [M.minus_succ,h.succ_previous e]

end Arithmetic

namespace Lists

variable {M L p} {good : A → Prop} (l : M.Lists L good) (h : M.Arithmetic)
include l h

theorem ext {x y : A} (e : M.length L x = M.length L y)
    (b : ∀ i, M.Lt i (M.length L x) → M.read L x i = M.read L y i) : x = y := by
  suffices hi : ∀ n, M.skip L x n = M.skip L y n → x = y by
    apply hi (M.length L x)
    rw [l.end_of_list h,e,l.end_of_list h]
  refine h.induct (P := fun i => M.skip L x i = M.skip L y i → x = y)
    (((Computed.binary L.skip (.const _) .id).eq (Computed.binary L.skip (.const _) .id)).imp
      (.const _)) ?_ ?_
  · rw [M.skip_zero,M.skip_zero]; exact id
  intro i ih d
  apply ih
  by_cases f : M.Le (M.length L x) i
  · rw [(l.at_end h ..).mpr f,(l.at_end h ..).mpr (e ▸ f)]
  have a : M.skip L x i ≠ M.zero := fun z => f ((l.at_end h ..).mp z)
  have r : M.skip L y i ≠ M.zero := fun z => f (e.symm ▸ (l.at_end h ..).mp z)
  have c := b i f
  rw [M.read_eq,M.read_eq] at c
  rw [M.skip_succ,M.skip_succ] at d
  exact (l.peel a).symm.trans (by rw [c,d,l.peel r])

variable {a k : A} (ok : ∀ j, M.Lt j k → good (M.binary p a j))

include ok

theorem length_fill (n : A) (e : M.Le n k) : M.length L (M.fill L p a k n) = n := by
  have r : M.Computed (M.fill L p a k) := Computed.binary (L.fill p) (.const _) .id
  refine h.induct (P := fun i => M.Le i k → M.length L (M.fill L p a k i) = i)
    ((Computed.id.le (.const _)).imp ((r.unary L.length).eq .id)) ?_ ?_ n e
  · intro _
    rw [M.fill_zero,l.length_zero h]
  intro i ih d
  have t := (h.succ_le ..).mp d
  have j : M.Lt (M.minus k (M.succ i)) k := by
    rw [← h.succ_le,← h.difference_succ t]
    exact h.trans (h.le_plus_right i _) (by rw [h.restore (h.le_of_lt t)]; exact h.le_self _)
  rw [h.fill_succ,l.length_push h (ok _ j),ih (h.le_of_lt t)]

theorem length_build : M.length L (M.build L p a k) = k := by
  rw [M.build_eq,l.length_fill h ok _ (h.le_self _)]

theorem read_build {i : A} (lt : M.Lt i k) :
    M.read L (M.build L p a k) i = M.binary p a i := by
  have r : M.Computed (M.fill L p a k) := Computed.binary (L.fill p) (.const _) .id
  have d : M.Computed (fun n => M.minus k n) := (Computed.const _).minus .id
  suffices step : ∀ n, M.Le n k → M.Le (M.minus k n) i →
      M.read L (M.fill L p a k n) (M.minus i (M.minus k n)) = M.binary p a i by
    have u := step k (h.le_self _) (by rw [h.minus_self]; exact h.zero_le _)
    rwa [h.minus_self,M.minus_zero,← M.build_eq] at u
  refine h.induct (P := fun n => M.Le n k → M.Le (M.minus k n) i →
      M.read L (M.fill L p a k n) (M.minus i (M.minus k n)) = M.binary p a i)
    ((Computed.id.le (.const _)).imp ((d.le (.const _)).imp
      ((r.binary L.read ((Computed.const _).minus d)).eq (.const _)))) ?_ ?_
  · intro _ le
    rw [M.minus_zero] at le
    exact (lt le).elim
  intro n ih le e
  have t := (h.succ_le ..).mp le
  have g := ok _ (h.lt_of_le_of_lt e lt)
  rw [h.fill_succ]
  by_cases b : M.minus k (M.succ n) = i
  · rw [b,h.minus_self,M.read_eq,M.skip_zero,l.head_push (b ▸ g)]
  have r' := h.lt_of_ne e b
  rw [h.difference_succ r',l.read_push h g,← h.difference_succ t]
  exact ih (h.le_of_lt t) (by rw [h.difference_succ t,h.succ_le]; exact r')

end Lists
end Model
end Idempotent_Ultrafilters.Higher.PRCode
