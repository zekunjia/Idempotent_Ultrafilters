module

public import Idempotent_Ultrafilters.MassObserveList
public import Idempotent_Ultrafilters.MassObserveSupport

/-! # The available child answers at an instruction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

set_option synthInstance.maxSize 512
variable (d : System N W v R)

namespace ListAll

variable {d} (l : d.ListAll) (c : Word ≃ ℕ)

def child (j i : ℕ) : Prop := (l.entry j).2.val.rank < (l.entry i).2.val.rank

theorem founded : WellFounded l.child :=
  InvImage.wf (fun j => (l.entry j).2.val.rank) wellFounded_lt

/-- Reserve slot zero for an absent child. -/
noncomputable def slot (i : ℕ) : ℕ → Option ℕ
  | 0 => none
  | j+1 => if l.child j i then some j else none

noncomputable def restrict (i : ℕ) (z : Sample) : Sample :=
  (z.1,fun j => ((l.slot i j).map z.2).getD false)

noncomputable def feed (i : ℕ) := l.restrict i ∘ sample c.toEmbedding l.pos

theorem read_lower (hv : Set.univ ∈ v) (i : ℕ) {q : V}
    (e : q ∈ earlier N d.B (l.entry i).2.val) :
    ∃ t : Sample → Bool, Continuous t ∧
      d.Meaning (constant (bit N (coords N d.H) q)) {y | t (l.feed c i y) = true} := by
  rcases mem_earlier.mp e with ⟨n,rfl⟩|⟨g,hg,b,hb,lt,rfl⟩
  · refine ⟨fun z => z.1 (c.symm n),(continuous_apply _).comp continuous_fst,?_⟩
    simpa only [seed,feed,Function.comp_apply,restrict,sample,Equiv.toEmbedding_apply,
      Equiv.apply_symm_apply] using (d.seed_visible n).meaning
  · obtain ⟨j,hj⟩ := l.onto (⟨g,hg⟩,⟨b,hb⟩)
    have a : l.child j i := by rw [child,hj]; exact lt
    refine ⟨fun z => z.2 (j+1),(continuous_apply _).comp continuous_snd,?_⟩
    simp only [feed,Function.comp_apply,restrict,slot,ite_eq_left a,Option.map_some,
      Option.getD_some,sample,pos,hj]
    exact d.shifted_answer ⟨_,hg⟩ ⟨_,hb⟩ hv

end ListAll

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
