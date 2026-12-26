module

public import Idempotent_Ultrafilters.MinimalTree
public import Mathlib.SetTheory.Ordinal.Family

/-! # Least ordinal rank among monotone limit-tree representations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set Filter

variable {I J : Type} {p v : UF}

noncomputable def Tree.rank : Tree I → Ordinal.{0}
  | .leaf _ _ => 0
  | .node u => ⨆ i, (u i).rank + 1

theorem Tree.child_lt (t : ℕ → Tree I) (i : ℕ) : (t i).rank < (Tree.node t).rank :=
  Ordinal.lt_iSup_add_one (fun n => (t n).rank) i

theorem Tree.rank_pull (t : Tree I) (f : (J → Bool) → I → Bool) (hc : Continuous f) :
    (t.pull f hc).rank = t.rank := by
  induction t with
  | leaf => rfl
  | node t ih => simp only [pull,rank,ih]

structure Tree.Least (p v : UF) (t : Tree ℕ) : Prop where
  mono : t.Mono
  computes : ∀ x, t.eval p x ↔ supp x ∈ v
  least : ∀ s : Tree ℕ, s.Mono → (∀ x, s.eval p x ↔ supp x ∈ v) → t.rank ≤ s.rank

theorem Represented.least_rank (hv : Represented p v) (hf : Free v) :
    ∃ t : ℕ → Tree ℕ, (Tree.node t).Least p v := by
  let S := {a : Ordinal.{0} | ∃ t : Tree ℕ,
    t.Mono ∧ (∀ x, t.eval p x ↔ supp x ∈ v) ∧ t.rank = a}
  obtain ⟨s,hs,e⟩ := hv
  obtain ⟨_,⟨t,ht,et,rfl⟩,m⟩ := Ordinal.lt_wf.has_min S ⟨_,s,hs,e,rfl⟩
  have l : t.Least p v :=
    ⟨ht,et,fun u hu eu => le_of_not_gt (m _ ⟨u,hu,eu,rfl⟩)⟩
  cases t with
  | node t => exact ⟨t,l⟩
  | leaf f hc =>
    obtain ⟨k,hk⟩ := continuous_bit_bound hc
    have ev (A : Mask) : f (bits A) = true ↔ A ∈ v :=
      (et (bits A)).trans (by rw [show supp (bits A) = A from support_bits _])
    apply False.elim
    apply empty_notMem (f := (v : Filter ℕ))
    apply (ev ∅).mp
    rw [hk _ (bits (Ici k)) (fun i hi => Bool.eq_iff_iff.mpr (by simp [hi.not_ge]))]
    exact (ev _).mpr (hf.tail k)

theorem Tree.Least.no_restriction {t : ℕ → Tree ℕ} (l : (Tree.node t).Least p v)
    (i : ℕ) (D : Mask) (_ : D ∈ v) (w : Mask) :
    ¬ ∀ x : Mask, (t i).eval p (bits (fill D w x)) ↔ x ∈ v := by
  intro e
  have m : (t i).Mono := l.mono i
  have c := continuous_fillBits D w
  have le := l.least _ (m.pull c (monotone_fillBits D w))
    (fun x => ((t i).eval_pull p _ c x).trans (e (supp x)))
  rw [Tree.rank_pull] at le
  exact (Tree.child_lt t i).not_ge le

end Idempotent_Ultrafilters.Selective
