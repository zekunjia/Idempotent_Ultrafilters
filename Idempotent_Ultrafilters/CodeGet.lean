module

public import Idempotent_Ultrafilters.CodeGetBase
public import Idempotent_Ultrafilters.CodeList

/-! # Second-order tests for list lookup -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible.D

variable {A α : Type} [Coded α] [Sorted α] {c : Ctx A}

theorem lookup_table {G : A → Set (List α × ℕ × α)} (hg : S c G) :
    D c fun a => LookupTable (G a) := by
  unfold LookupTable
  apply D.conj
  · apply D.all
    apply D.all
    exact ((T.nil.pair (T.var.num.pair T.var)).mem hg.num.num).neg
  apply D.conj
  · apply D.all
    apply D.all
    apply D.all
    have x := T.var (c := c) (α := α)
    have l := T.var (c := c.num α) (α := List α)
    have y := T.var (c := (c.num α).num (List α)) (α := α)
    exact (((x.num.num.cons l.num).pair ((T.const 0).pair y)).mem hg.num.num.num).iff
      (x.num.num.eq y)
  · apply D.all
    apply D.all
    apply D.all
    apply D.all
    have x := T.var (c := c) (α := α)
    have l := T.var (c := c.num α) (α := List α)
    have i := T.var (c := (c.num α).num (List α)) (α := ℕ)
    have y := T.var (c := ((c.num α).num (List α)).num ℕ) (α := α)
    exact (((x.num.num.num.cons l.num.num).pair ((i.num.add (T.const 1)).pair y)).mem
      hg.num.num.num.num).iff ((l.num.num.pair (i.num.pair y)).mem hg.num.num.num.num)

theorem get {l : A → List α} {i : A → ℕ} {x : A → α}
    (hl : T c l) (hi : T c i) (hx : T c x) : D c fun a => (l a)[i a]? = some (x a) := by
  have test : D c fun a => ∃ G, LookupTable G ∧ (l a,i a,x a) ∈ G := by
    apply D.exSet
    exact (lookup_table S.var).conj ((hl.set.pair (hi.set.pair hx.set)).mem S.var)
  exact test.congr fun _ => lookup_iff _ _ _

end Idempotent_Ultrafilters.Constructible.D
