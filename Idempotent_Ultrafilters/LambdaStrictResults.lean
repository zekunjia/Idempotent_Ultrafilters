module

public import Idempotent_Ultrafilters.LambdaStrictRows

/-! # Meaning and sharpness of the three-sort comparison -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

open Henkin PRCode Arith

theorem presented_iff {p : Form Γ} (c : SmallCtx Γ) (l : Low.LocalForm p) :
    Bare [] ((p.expand language).iff (present p)) :=
  converted c (l.expand language) (p.expand_unindexed language)

theorem presented_holds {p : Form []} (l : Low.LocalForm p) :
    (present p).holds () ↔ p.holds () :=
  ((Form.holds_iff _ _ _).mp (sound (presented_iff (by simp [SmallCtx]) l))).symm.trans
    (p.holds_expand language ())

theorem consequence_local {p : Form []} (l : Low.LocalForm p) :
    Low.LocalForm (consequence p) := by
  have e := Low.erase_local (p.wk (τ := F))
  rw [Low.erase_wk,l.fixed] at e
  exact ⟨.inr (.inr rfl),Low.free_local _,e⟩

theorem no_truth : ¬ Derive [] (present (consequence truthSets)) := by
  intro d
  exact Conclusions.no_truth false (.mp (presented_iff (by simp [SmallCtx])
    (consequence_local Low.truthSets_local)).right d.toBare)

/-- The consequent may be an arbitrary closed formula of the target
calculus. No translation of that formula back to an indexed one is needed. -/
noncomputable def underFilter (q : Form []) : Form [] :=
  .all F (.imp (present (free (.var .zero))) q.wk)

theorem no_sufficient {q : Form []} (d : Derive [] (.imp q (present truthSets))) :
    ¬ Derive [] (underFilter q) := by
  intro e
  obtain ⟨u,h⟩ := has_free
  have a : (present (free (Γ := [F]) (.var .zero))).holds ((),u) := by
    have b := presented_iff (Γ := [F]) (by simp [SmallCtx,Small]) (Low.free_local (.var .zero))
    have z := Proof.sound b.left ((),u) (fun _ j => (List.not_mem_nil j).elim)
    exact z (((free (Γ := [F]) (.var .zero)).holds_expand language ((),u)).mpr h)
  have y := (q.holds_wk (τ := F) () u).mp ((sound e.toBare) u a)
  exact satisfaction_false ((presented_holds Low.truthSets_local).mp (sound d.toBare y))

theorem comparison :
    Derive [] (present searchSentence) ∧
    (∀ {Δ : Ctx}, SmallCtx Δ → ∀ {p : Form (R::Δ)}, Henkin.Arithmetic p →
      ∀ u : Var Δ F, Derive [] (present (close (.imp (free (.var u))
        (disagreement (.var u) p))))) ∧
    (∀ n, Derive [] (present (treeSentence n))) ∧
    (¬ Derive [] (present (consequence truthSets))) ∧
    Derive [present truthSets] (present boundedTreeUniform) ∧
    Derive [] (present codedQueries) :=
  ⟨search,arithmetic,fixed,no_truth,trees,queries⟩

end Idempotent_Ultrafilters.Higher.Lambda.Strict
