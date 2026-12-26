module

public import Idempotent_Ultrafilters.CodeGet
public import Idempotent_Ultrafilters.CodeForms

/-!
# Definability of satisfaction on coded names

All quantifiers used to verify a satisfaction table range over coded
finite objects or sets of their numerical codes. No quantification over
sets of sets occurs in the defining relation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible.D

variable {A α : Type} [Coded α] [Sorted α] {c : Ctx A}
  {U : A → Set α} {E R : A → Set (α × α)}
  {φ : A → Form} {l : A → List α}

theorem atom_test {i j : A → ℕ} (hr : S c R) (hi : T c i) (hj : T c j) (hl : T c l) :
    D c fun a => ∃ x y, (l a)[i a]? = some x ∧ (l a)[j a]? = some y ∧ (x,y) ∈ R a := by
  apply D.ex
  apply D.ex
  have x := T.var (c := c) (α := α)
  have y := T.var (c := c.num α) (α := α)
  exact (D.get hl.num.num hi.num.num x.num).conj
    ((D.get hl.num.num hj.num.num y).conj ((x.num.pair y).mem hr.num.num))

theorem sat_table {H : A → Set (Form × List α)}
    (hu : S c U) (he : S c E) (hr : S c R) (hh : S c H) :
    D c fun a => SatTable (U a) (E a) (R a) (H a) := by
  unfold SatTable
  apply D.conj
  · apply D.all
    apply D.all
    apply D.all
    have i := T.var (c := c) (α := ℕ)
    have j := T.var (c := c.num ℕ) (α := ℕ)
    have l := T.var (c := (c.num ℕ).num ℕ) (α := List α)
    exact (((i.num.num.fmem j.num).pair l).mem hh.num.num.num).iff
      (atom_test hr.num.num.num i.num.num j.num l)
  apply D.conj
  · apply D.all
    apply D.all
    apply D.all
    have i := T.var (c := c) (α := ℕ)
    have j := T.var (c := c.num ℕ) (α := ℕ)
    have l := T.var (c := (c.num ℕ).num ℕ) (α := List α)
    exact (((i.num.num.feq j.num).pair l).mem hh.num.num.num).iff
      (atom_test he.num.num.num i.num.num j.num l)
  apply D.conj
  · apply D.all
    apply D.all
    have f := T.var (c := c) (α := Form)
    have l := T.var (c := c.num Form) (α := List α)
    exact ((f.num.fneg.pair l).mem hh.num.num).iff ((f.num.pair l).mem hh.num.num).neg
  apply D.conj
  · apply D.all
    apply D.all
    apply D.all
    have f := T.var (c := c) (α := Form)
    have g := T.var (c := c.num Form) (α := Form)
    have l := T.var (c := (c.num Form).num Form) (α := List α)
    exact (((f.num.num.fconj g.num).pair l).mem hh.num.num.num).iff
      (((f.num.num.pair l).mem hh.num.num.num).conj ((g.num.pair l).mem hh.num.num.num))
  · apply D.all
    apply D.all
    have f := T.var (c := c) (α := Form)
    have l := T.var (c := c.num Form) (α := List α)
    apply ((f.num.fex.pair l).mem hh.num.num).iff
    apply D.ex
    have x := T.var (c := (c.num Form).num (List α)) (α := α)
    exact (x.mem hu.num.num.num).conj ((f.num.num.pair (x.cons l.num)).mem hh.num.num.num)

theorem holds (hu : S c U) (he : S c E) (hr : S c R) (hf : T c φ) (hl : T c l) :
    D c fun a => (φ a).Holds (U a) (fun x y => (x,y) ∈ E a) (fun x y => (x,y) ∈ R a) (l a) := by
  have test : D c fun a => ∃ H, SatTable (U a) (E a) (R a) H ∧ (φ a,l a) ∈ H := by
    apply D.exSet
    exact (sat_table hu.set he.set hr.set S.var).conj ((hf.set.pair hl.set).mem S.var)
  exact test.congr fun _ => holds_iff_table _ _ _ _ _

end Idempotent_Ultrafilters.Constructible.D
