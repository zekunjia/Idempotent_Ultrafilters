module

public import Idempotent_Ultrafilters.MassRelocateAnswer
public import Idempotent_Ultrafilters.LawSingleCoverage

/-! # A complete listing including all translates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

set_option synthInstance.maxSize 512
variable (d : System N W v R)

abbrev Pair := Member (masks N) × Member d.B

structure ListAll where
  entry : ℕ → d.Pair
  onto : Function.Surjective entry
  available : omegaGraph (fun i => ZFSet.pair (entry i).1.val (entry i).2.val) ∈ W

theorem origin_eq (a : Member d.B) (m : ℕ) :
    row N (coords N d.H) (d.relocate (origin d.model) a).val m =
      row N (coords N d.H) a.val m := by
  have x := (Visible.row d (d.relocate (origin d.model) a) m).event
  have y := (Visible.row d a m).event
  conv => lhs; rw [x.2.1]
  conv => rhs; rw [y.2.1]
  apply congrArg omegaGraph
  funext i
  ext z
  by_cases h : z ∈ world N d.H
  · have q := d.mem_relocated (origin d.model) a h m i
    exact q.trans (by simp only [origin,turn_empty h])
  · exact iff_of_false (fun e => h (d.stage.alg.sub _ (x.2.2.1 i) e))
      (fun e => h (d.stage.alg.sub _ (y.2.2.1 i) e))

namespace ListAll

variable {d} (l : d.ListAll)

noncomputable def pos (i : ℕ) := d.relocate (l.entry i).1 (l.entry i).2

theorem complete : d.Complete l.pos := by
  intro a
  obtain ⟨i,ei⟩ := l.onto (origin d.model,a)
  refine ⟨i,fun m => ?_⟩
  rw [pos,ei]
  simp only [d.origin_eq]
  exact ⟨Below.refl d.model d.charge _,Below.refl d.model d.charge _⟩

end ListAll

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
