module

public import Idempotent_Ultrafilters.LawLiteralListing

/-! # The same literal equations hold on the probability space and at generic points -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Circuit.Position.Lists

variable {f : ℕ → Position N} {C : Listing} (a : Lists f C) (d : System N W v R)

include a

theorem interprets : Interprets d.law numbers.toEmbedding (label d ∘ f) C.tests := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun m => ?_
  filter_upwards [(f i).program.tree_equation d (f i).query m] with y hy
  let z := sample numbers.toEmbedding (label d ∘ f) y
  let β := fun j => y (.inr ((f i).program.gateLabel d j,none))
  have ans := a.answers i z β (by
    intro j ej
    simp only [z,sample,Function.comp_apply,label,ej,β])
  obtain ⟨b,hb,q⟩ := (f i).substitute (z.1,β) m
  change (C.term i).test ((z.1,C.answers i z),m) = _
  rw [a.eq,ans]
  exact q.trans (hy _ (by intro n; simp only [z,sample,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]) hb)

theorem direct (hn : N.Countable) : d.Direct (label d ∘ f) C.tests := by
  intro H gen z seed ans i m
  let β := fun j => Decidable.decide
    (d.stage.Hit H (d.answer ((f i).program.gateLabel d j).val))
  have sub := a.answers i z β (by
    intro j ej
    apply Bool.eq_iff_iff.mpr
    simpa only [β,decide_eq_true_eq,Function.comp_apply,label,ej] using ans j)
  obtain ⟨b,hb,q⟩ := (f i).substitute (z.1,β) m
  rw [Listing.tests,a.eq,sub]
  refine (iff_of_eq (congrArg (· = true) q)).trans ?_
  exact (f i).program.tree_hit d hn gen (f i).query (z.1,b) seed
    (fun j h => by simp only [hb j h,β,decide_eq_true_eq]) m

end Circuit.Position.Lists

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
