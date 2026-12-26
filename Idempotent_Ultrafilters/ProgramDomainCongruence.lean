module

public import Idempotent_Ultrafilters.ProgramDomainBounds
public import Idempotent_Ultrafilters.ProgramTerms

/-! # Arithmetic term evaluation depends only on occurring variables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic

variable {A : Type} {M : Model A} (h : M.Arithmetic)
include h

theorem test_agree (s t : A) : M.Test (fun p => ∀ i, M.termCount i p ≠ M.zero →
    M.entry s i = M.entry t i) := by
  have x : M.Computed M.left := Computed.id.unary PRCode.left
  have y : M.Computed M.right := Computed.id.unary PRCode.right
  have miss := h.test_ex_le (P := fun p i => M.termCount i p ≠ M.zero ∧ M.entry s i ≠ M.entry t i)
    ((((y.binary PRCode.termCount x).eq (.const M.zero)).neg).and
      (((Computed.const s).binary PRCode.entry y).eq ((Computed.const t).binary PRCode.entry y)).neg)
  apply miss.neg.congr
  intro p
  constructor
  · intro d i ne
    by_contra bad
    exact d ⟨i,h.term_bound ne,ne,bad⟩
  rintro c ⟨i,_,ne,bad⟩
  exact bad (c i ne)

theorem tv_congr {s t p : A} (agree : ∀ i, M.termCount i p ≠ M.zero →
    M.entry s i = M.entry t i) : M.tv s p = M.tv t p := by
  have c (x : A) : M.Computed (M.tv x) := Computed.binary PRCode.tv (.const x) .id
  refine h.strong (P := fun n => (∀ i, M.termCount i n ≠ M.zero → M.entry s i = M.entry t i) →
    M.tv s n = M.tv t n) ((h.test_agree s t).imp ((c s).eq (c t))) ?_ p agree
  intro n ih e
  obtain ⟨k,a,rfl⟩ : ∃ k a, M.pair k a = n := ⟨_,_,h.pair_left_right n⟩
  rw [h.tv_pair,h.tv_pair]
  by_cases z : k = M.zero
  · rw [ite_eq_left z,ite_eq_left z]
    apply e
    simpa only [h.termCount_pair,ite_eq_left z,ite_true] using h.one_ne_zero
  have u := h.operand a z
  rw [ite_eq_right z,ite_eq_right z]
  by_cases v : k = M.num 2
  · rw [ite_eq_left v,ite_eq_left v]
    apply congrArg M.succ
    refine ih a u fun i b => e i ?_
    simpa only [h.termCount_pair,ite_eq_right z,ite_eq_left v] using b
  rw [ite_eq_right v,ite_eq_right v]
  by_cases op : k = M.num 3 ∨ k = M.num 4
  · have eq (i : A) : M.termCount i (M.pair k a) =
        M.plus (M.termCount i (M.left a)) (M.termCount i (M.right a)) := by
      rw [h.termCount_pair]
      rcases op with add|mul
      · simp only [ite_eq_right z,ite_eq_right v,ite_eq_left add]
      · simp only [ite_eq_right z,ite_eq_right v,ite_eq_left mul,ite_self]
    have l := ih _ (h.lt_of_le_of_lt (h.parts_le a).1 u) (fun i b => e i
      (by rw [eq,ne_eq,h.plus_zero_iff];exact fun t => b t.1))
    have r := ih _ (h.lt_of_le_of_lt (h.parts_le a).2 u) (fun i b => e i
      (by rw [eq,ne_eq,h.plus_zero_iff];exact fun t => b t.2))
    rw [l,r]
  simp only [ite_eq_right (not_or.mp op).1,ite_eq_right (not_or.mp op).2]

end Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic
