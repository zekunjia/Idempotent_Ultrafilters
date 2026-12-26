module

public import Idempotent_Ultrafilters.MassHull

/-! # Lifting charge-preserving involutions to event streams -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName
open scoped symmDiff

variable {M : Set V} {d : Space M}

/-- The involution is required only on the approximating algebra. -/
structure Shift (d : Space M) where
  pull : V → V
  term : Endomap M pull
  stable : ∀ A ∈ d.C, pull A ∈ d.C
  inv : ∀ A ∈ d.C, pull (pull A) = A
  diff : ∀ A ∈ d.C, ∀ B ∈ d.C, pull (A \ B) = pull A \ pull B
  preserve : ∀ A ∈ d.C, d.w (pull A) = d.w A

namespace Shift

variable (u : d.Shift) {s t A B : V}

noncomputable def act (s : V) : V := omegaGraph (fun i => u.pull (readAt s i))

@[simp] theorem readAt_act (s : V) (i : ℕ) :
    readAt (u.act s) i = u.pull (readAt s i) := readAt_graph _ i

theorem internal : Endomap M u.act := by
  intro k a ha
  unfold act
  apply Term.graph_by d.model
  exact u.term (ha.weaken.readAt ((first M k).num d.model) d.model)

theorem preserve_diff (ha : A ∈ d.C) (hb : B ∈ d.C) :
    d.w (u.pull A \ u.pull B) = d.w (A \ B) := by
  rw [← u.diff _ ha _ hb,u.preserve _ (d.alg.diff _ ha _ hb)]

theorem preserve_symm (ha : A ∈ d.C) (hb : B ∈ d.C) :
    d.w (u.pull A ∆ u.pull B) = d.w (A ∆ B) := by
  have mem := fun {x : V} (e : x ∈ d.C) => d.model.transitive d.alg.family e
  rw [d.charge.symm_eq d.model (mem (u.stable _ ha)) (mem (u.stable _ hb)),
    d.charge.symm_eq d.model (mem ha) (mem hb),u.preserve_diff ha hb,u.preserve_diff hb ha]

theorem event (hs : d.Event s) : d.Event (u.act s) := by
  refine ⟨Endomap.closed u.internal hs.1,congrArg omegaGraph (funext fun i => (u.readAt_act s i).symm),
    fun i => by rw [readAt_act]; exact u.stable _ (hs.2.2.1 i),?_⟩
  intro k
  obtain ⟨n,hn⟩ := hs.2.2.2 k
  refine ⟨n,fun i hi j hj => ?_⟩
  rw [readAt_act,readAt_act,u.preserve_symm (hs.2.2.1 i) (hs.2.2.1 j)]
  exact hn i hi j hj

theorem twice (hs : d.Event s) : u.act (u.act s) = s := by
  refine Eq.trans (congrArg omegaGraph ?_) hs.2.1.symm
  funext i
  rw [readAt_act,u.inv _ (hs.2.2.1 i)]

theorem vol (hs : d.Event s) : volume d.w (u.act s) = volume d.w s := by
  apply congrArg (Filter.limUnder Filter.atTop)
  funext i
  rw [readAt_act,u.preserve _ (hs.2.2.1 i)]

theorem order (hs : d.Event s) (ht : d.Event t) :
    Below d.w (u.act s) (u.act t) ↔ Below d.w s t := by
  have eq : (fun i => d.w (readAt (u.act s) i \ readAt (u.act t) i)) =
      (fun i => d.w (readAt s i \ readAt t i)) := by
    funext i
    rw [readAt_act,readAt_act,u.preserve_diff (hs.2.2.1 i) (ht.2.2.1 i)]
  rw [Below,eq]
  rfl

end Shift

end Idempotent_Ultrafilters.Universe.Mass.Space
