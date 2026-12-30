module

public import Idempotent_Ultrafilters.LawReindexAssembly
public import Idempotent_Ultrafilters.LawReindexLimit
public import Idempotent_Ultrafilters.LawReindexPattern

/-! # Every saturated observation has a ground test program

The induction is on the rank of the original row label, simultaneously
for every ground translation. A finite approximation consults only the
mask and lower answers. The fast limit and the final oracle are genuine
ground instructions, not operations in an external countable listing.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set MeasureTheory Filter Circuit

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}
  (d : System N W v R) (hm : N.Countable) (hv : univ ∈ v)

include hm hv

theorem compiled_shift (a : Member d.B) (g : Member (masks N)) :
    ∃ P : Program N, ∀ m, d.Meaning (row N (coords N d.H) (P.tag d).val m)
      {y | y (.inr (d.relocate g a,some m)) = true} := by
  induction a using (InvImage.wf (fun b : Member d.B => b.val.rank)
      wellFounded_lt).induction generalizing g with
  | h a ih =>
    let T (m : ℕ) := {y : Sheet d.B | y (.inr (d.relocate g a,some m)) = true}
    have seen (m) : d.Meaning (d.moved g a m) (T m) := by
      rw [← d.relocate_eq]
      exact (Visible.row d _ m).meaning
    have test (m) : d.Express (T m) := by
      apply Express.from_limit Express.nor (seen m)
      intro i
      obtain ⟨F,sub,fin,dep⟩ := d.moved_support g a m i
      apply Express.pattern Express.nor ((d.moved_event g a m).2.2.1 i) fin dep
      intro j
      rcases mem_earlier.mp (sub j.property) with ⟨n,e⟩|⟨u,mu,b,mb,lt,e⟩
      · rw [← e]
        exact ⟨_,(d.seed_visible n).meaning,Express.seed d n⟩
      rw [e]
      obtain ⟨Q,q⟩ := ih ⟨b,mb⟩ lt ⟨u,mu⟩
      exact ⟨_,d.shifted_answer ⟨u,mu⟩ ⟨b,mb⟩ hv,
        Express.answer hm hv (d.relocate ⟨u,mu⟩ ⟨b,mb⟩) Q q⟩
    obtain ⟨Q,q,_⟩ := Express.assemble (d.moved_mem g a) seen test
    exact ⟨Q,q⟩

/-- All digits of a given observation are represented by one program
chosen in the smaller model. -/
theorem compiled (a : Member d.B) :
    ∃ P : Program N, ∀ m, d.Meaning (row N (coords N d.H) (P.tag d).val m)
      {y | y (.inr (a,some m)) = true} := by
  obtain ⟨P,e⟩ := d.compiled_shift hm hv a (origin d.model)
  refine ⟨P,fun m => (e m).congr ?_⟩
  have t := (Visible.row d (d.relocate (origin d.model) a) m).meaning
  rw [d.origin_eq] at t
  exact t.unique (Visible.row d a m).meaning

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
