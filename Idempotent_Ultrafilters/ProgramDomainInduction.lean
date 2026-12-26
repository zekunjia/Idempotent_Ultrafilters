module

public import Idempotent_Ultrafilters.ProgramArithmeticHistory

/-! # Strong induction for tests with numerical parameters

First collect the finitely many numerical parameters of a computed
expression into one number. Then apply bounded search to the program
testing for failure. No induction on arbitrary predicates is assumed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Model

variable {A : Type} {M : Model A}

private theorem pack_args (h : M.Arithmetic) {n : ℕ} (a : Fin n → A) :
    ∃ x : A, ∃ g : Fin n → PRCode 1, ∀ i, M.unary (g i) x = a i := by
  induction n with
  | zero => exact ⟨M.zero, Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨y,g,e⟩ := ih (Fin.tail a)
    refine ⟨M.pair (a 0) y,Fin.cons PRCode.left (fun i => (g i).at1 PRCode.right),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact h.left_pair _ _
    | succ i =>
      rw [Fin.cons_succ,unary,M.run_at1]
      change M.unary (g i) (M.right (M.pair (a 0) y)) = _
      rw [h.right_pair]
      exact e i

theorem Computed.program (h : M.Arithmetic) {f : A → A} (d : M.Computed f) :
    ∃ (x : A) (p : PRCode 2), ∀ i, M.binary p x i = f i := by
  induction d with
  | id => exact ⟨M.zero,.get 1,fun i => M.run_get 1 _⟩
  | const a => exact ⟨a,.get 0,fun i => M.run_get 0 _⟩
  | @apply n p f _ ih =>
    choose x q e using ih
    obtain ⟨a,g,u⟩ := pack_args h x
    refine ⟨a,p.comp (fun j => (q j).at2 ((g j).at1 (.get 0)) (.get 1)),?_⟩
    intro i
    rw [Model.binary,M.run_comp]
    apply congrArg (M.run p)
    funext j
    rw [M.run_at2,M.run_at1,M.run_get,M.run_get]
    change M.binary (q j) (M.unary (g j) a) i = _
    rw [u,e]

private theorem flag (h : M.Arithmetic) {P : A → Prop} (hp : M.Test P) :
    ∃ f : A → A, M.Computed f ∧ ∀ i, f i = M.zero ↔ P i := by
  induction hp with
  | eq a b => exact ⟨_,a.binary PRCode.equal b,fun _ => h.equal_iff ..⟩
  | bot => exact ⟨_,.const M.one,fun _ => iff_of_false h.one_ne_zero id⟩
  | imp _ _ ih jh =>
    obtain ⟨f,a,e⟩ := ih
    obtain ⟨g,b,u⟩ := jh
    refine ⟨_,a.branch b (.const M.zero),fun i => ?_⟩
    simp only [← e,← u]
    by_cases z : f i = M.zero
    · rw [z,M.branch_zero]; simp
    rw [h.branch_ne z]
    simp [z]
  | and _ _ ih jh =>
    obtain ⟨f,a,e⟩ := ih
    obtain ⟨g,b,u⟩ := jh
    refine ⟨_,a.plus b,fun i => ?_⟩
    rw [h.plus_zero_iff,e,u]

theorem Arithmetic.strong (h : M.Arithmetic) {P : A → Prop} (hp : M.Test P)
    (step : ∀ n, (∀ i, M.Lt i n → P i) → P n) : ∀ n, P n := by
  obtain ⟨f,c,e⟩ := flag h hp.neg
  obtain ⟨a,p,u⟩ := c.program h
  intro n
  by_contra bad
  have first := h.find_hit (p := p) (x := a) (y := n) (by rw [u,e];exact bad)
  rw [u,e] at first
  apply first
  apply step
  intro i lt
  by_contra no
  exact h.find_miss lt (by rw [u,e];exact no)

/-- Bounded quantification is admissible within a numerical induction test. -/
theorem Arithmetic.test_ex_le (h : M.Arithmetic) {P : A → A → Prop}
    (hp : M.Test fun z => P (M.left z) (M.right z)) : M.Test fun i =>
      ∃ j, M.Le j i ∧ P i j := by
  obtain ⟨f,c,e⟩ := flag h hp
  obtain ⟨a,p,u⟩ := c.program h
  let q : PRCode 2 := p.at2 (PRCode.left.at1 (.get 0)) (PRCode.pair.at2 (PRCode.right.at1 (.get 0)) (.get 1))
  have eq (i j : A) : M.binary q (M.pair a i) j = M.zero ↔ P i j := by
    unfold q binary
    rw [M.run_at2,M.run_at1,M.run_at2,M.run_at1,M.run_get,M.run_get]
    change M.binary p (M.left (M.pair a i)) (M.pair (M.right (M.pair a i)) j) = M.zero ↔ _
    rw [h.left_pair,h.right_pair,u,e,h.left_pair,h.right_pair]
  have v : M.Computed fun i => M.pair a i := Computed.binary PRCode.pair (.const _) .id
  have w := Computed.binary (PRCode.find q) v .id
  apply ((v.binary q w).eq (.const M.zero)).congr
  intro i
  obtain ⟨le,hit⟩ := h.find_bounds q (M.pair a i) i
  refine ⟨fun yes => ⟨_,le,(eq ..).mp yes⟩,?_⟩
  rintro ⟨j,hj,yes⟩
  rcases hit with t|t
  · have b := h.find_le ((eq i j).mpr yes) i
    rw [t] at b
    change M.binary q (M.pair a i) (M.find q (M.pair a i) i) = _
    rw [t]
    exact (eq i i).mpr ((h.antisymm b hj).symm ▸ yes)
  exact t

end Idempotent_Ultrafilters.Higher.PRCode.Model
