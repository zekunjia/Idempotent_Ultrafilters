module

public import Idempotent_Ultrafilters.LambdaSKCompiler
public import Idempotent_Ultrafilters.LambdaStrictResults

/-! # All six consequences in finite-type combinatory arithmetic -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.SK

variable {Γ Δ Θ Ξ Ω : Ctx} {σ τ υ : Ty}

open Henkin PRCode

noncomputable def present (p : Form Γ) := translate (p.expand language)

theorem legal (p : Form Γ) : Legal (present p) := translate_legal _

theorem presented_holds (p : Form []) :
    (present p).holds () ↔ p.holds () :=
  ((Form.holds_iff _ _ _).mp (sound (converted (p.expand_unindexed language)))).trans
    (p.holds_expand language ())

theorem obstruction {q : Form []} (d : Derive [] (.imp q (present truthSets))) :
    ¬ q.holds () :=
  fun e => satisfaction_false ((presented_holds _).mp (sound d.toBare e))

/-- No translation of the proposed closed target is required. -/
theorem no_sufficient_target {q : Form []} (d : Derive [] (.imp q (present truthSets))) :
    ¬ Derive [] (.all F (.imp (present (free (.var .zero))) q.wk)) := by
  intro e
  obtain ⟨u,hu⟩ := has_free
  let p := free (Γ := [F]) (.var .zero)
  have b := Proof.sound (converted (p.expand_unindexed language)).right ((),u)
    (fun _ j => (List.not_mem_nil j).elim)
  exact obstruction d ((q.holds_wk (τ := F) () u).mp
    ((sound e.toBare) u (b ((p.holds_expand language ((),u)).mpr hu))))

theorem no_sufficient {q : Form []} (d : Derive [] (.imp (present q) (present truthSets))) :
    ¬ Derive [] (present (consequence q)) := by
  intro e
  have h := (consequence_iff q).mp ((presented_holds _).mp (sound e.toBare))
  exact obstruction d ((presented_holds q).mpr h)

theorem comparison :
    Derive [] (present searchSentence) ∧
    (∀ {Δ : Ctx} {p : Form (R::Δ)}, Henkin.Arithmetic p →
      ∀ u : Var Δ F, Derive [] (present (close (.imp (free (.var u))
        (disagreement (.var u) p))))) ∧
    (∀ n, Derive [] (present (treeSentence n))) ∧
    (¬ Derive [] (present (consequence truthSets))) ∧
    Derive [present truthSets] (present boundedTreeUniform) ∧
    Derive [] (present codedQueries) := by
  have k := Vocabulary.labels_tree.toCore
  refine ⟨compile (Vocabulary.search_derivation k),
    fun a u => compile (Vocabulary.arithmetic_derivation k a u),
    fun n => compile (Vocabulary.fixed_derivation k n),?_,
    compile Conclusions.trees,compile Conclusions.coded⟩
  exact fun d => Conclusions.no_truth false
    ((conserves ((consequence truthSets).expand_unindexed language)).mp d)

theorem three_sort_subsystem {p : Form Γ} {H : List (Form Γ)} (d : Strict.Derive H p) :
    Derive (H.map translate) (translate p) := compile d.toBare

theorem common_strength {p : Form Γ} (c : Strict.SmallCtx Γ) (l : Low.LocalForm p) :
    Strict.Derive [] (Strict.present p) ↔ Derive [] (present p) := by
  refine Iff.trans ?_ (conserves (p.expand_unindexed language)).symm
  exact ⟨fun d => .mp (Strict.presented_iff c l).right d.toBare,
    fun d => Strict.normalize (Low.conserve c (by simp) (l.expand language) d)⟩

end Idempotent_Ultrafilters.Higher.Lambda.SK
