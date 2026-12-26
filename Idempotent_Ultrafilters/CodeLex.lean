module

public import Idempotent_Ultrafilters.CodeWordBase
public import Idempotent_Ultrafilters.CodeList

/-! # Definability of length-lexicographic comparison of token lists -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible.D

variable {A α : Type} [Coded α] [Sorted α] {c : Ctx A}

theorem length_closed {H : A → Set (List α × ℕ)} (hh : S c H) :
    D c fun a => LengthClosed (H a) := by
  unfold LengthClosed
  apply ((T.nil.pair (T.const 0)).mem hh).conj
  apply D.all
  apply D.all
  apply D.all
  exact ((T.var.num.pair T.var).mem hh.num.num.num).imp
    (((T.var.num.num.cons T.var.num).pair (T.var.add (T.const 1))).mem hh.num.num.num)

theorem length {l : A → List α} {n : A → ℕ} (hl : T c l) (hn : T c n) :
    D c fun a => (l a).length = n a := by
  simp only [length_iff]
  apply D.allSet
  exact (D.length_closed S.var).imp ((hl.set.pair hn.set).mem S.var)

variable {r : A → Set ℕ} {l u : A → Tokens}

private theorem token_step {H : A → Set (Tokens × Tokens)} (hr : S c r) (hh : S c H)
    {i j k m : A → ℕ} (hi : T c i) (hj : T c j) (hk : T c k) (hm : T c m)
    (hl : T c l) (hu : T c u) :
    D c fun a => (L (r a) (i a) (k a) ∨ (i a = k a ∧ j a < m a)) →
      ((i a,j a) :: l a,(k a,m a) :: u a) ∈ H a :=
  (((hi.cell hk).mem hr).disj ((hi.eq hk).conj (hj.lt hm))).imp
    ((((hi.pair hj).cons hl).pair ((hk.pair hm).cons hu)).mem hh)

theorem lex_closed {H : A → Set (Tokens × Tokens)} (hr : S c r) (hh : S c H) :
    D c fun a => LexClosed (r a) (H a) := by
  unfold LexClosed
  apply D.conj
  · apply D.all
    apply D.all
    exact (T.nil.pair (T.var.num.cons T.var)).mem hh.num.num
  apply D.conj
  · iterate 6 apply D.all
    exact token_step hr.num.num.num.num.num.num hh.num.num.num.num.num.num
      T.var.num.num.num.num.num T.var.num.num.num.num T.var.num.num.num
      T.var.num.num T.var.num T.var
  · iterate 3 apply D.all
    exact ((T.var.num.pair T.var).mem hh.num.num.num).imp
      (((T.var.num.num.cons T.var.num).pair (T.var.num.num.cons T.var)).mem hh.num.num.num)

theorem lex (hr : S c r) (hl : T c l) (hu : T c u) :
    D c fun a => List.Lex (Prod.Lex (L (r a)) (· < ·)) (l a) (u a) := by
  simp only [lex_iff]
  apply D.allSet
  exact (D.lex_closed hr.set S.var).imp ((hl.set.pair hu.set).mem S.var)

theorem shortlex (hr : S c r) (hl : T c l) (hu : T c u) :
    D c fun a => List.Shortlex (Prod.Lex (L (r a)) (· < ·)) (l a) (u a) := by
  have test : D c fun a => ∃ i j : ℕ, (l a).length = i ∧ (u a).length = j ∧
      (i < j ∨ (i = j ∧ List.Lex (Prod.Lex (L (r a)) (· < ·)) (l a) (u a))) := by
    apply D.ex
    apply D.ex
    exact (length hl.num.num T.var.num).conj ((length hu.num.num T.var).conj
      ((T.var.num.lt T.var).disj ((T.var.num.eq T.var).conj (lex hr.num.num hl.num.num hu.num.num))))
  exact test.congr fun _ => by simp [List.shortlex_def]

end Idempotent_Ultrafilters.Constructible.D
