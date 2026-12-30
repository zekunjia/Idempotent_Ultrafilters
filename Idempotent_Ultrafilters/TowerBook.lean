module

public import Idempotent_Ultrafilters.TowerBookOrder
public import Idempotent_Ultrafilters.TowerStage

/-!
# A book of real codes with prescribed small ordinals

Enumerate all real requirements by a short well-order. At each index,
among all codes combining the requirement with the prescribed ordinal,
choose a code using the same well-order. The book is a graph in the
model. Its individual stage enumerations are recovered from the codes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName

variable {M : Set V} {K : V} {f : V → V}

namespace Book

theorem graph_of_term (h : TransitiveZF M) (mk : K ∈ M)
    (t : Term M fun v : Env 1 => f (v 0)) : graph K f ∈ M := by
  obtain ⟨G,mg,e⟩ := t.graph_mem h mk
  have eq : graph K f = G := ZFSet.ext fun z => graph_mem_iff.trans (e z).symm
  rwa [eq]

private noncomputable def options (M : Set V) (c : V) (r : Set ℕ) :=
  ZFSet.sep (fun z => ∃ g ∈ M, Payload M (asReal z) c g r) (family (reals M))

private theorem options_term (h : TransitiveZF M) {k : ℕ}
    {c : Env k → V} {r : Env k → Set ℕ} (hc : Term M c) (hr : RealTerm M r) :
    Term M fun v => options M (c v) (r v) := by
  apply WellOrdering.restrictTerm h (reals_mem h)
  apply Hierarchy.exValue
  exact payload_def h ((first M k).toReal h).weaken hc.weaken.weaken
    (first M (k+1)) hr.weaken.weaken

theorem select (h : TransitiveZF M) (k : FirstUncountable M K) (choice : RealChoice M)
    (mf : graph K f ∈ M) (bound : ∀ i ∈ K, f i ∈ K)
    {r : V → Set ℕ} (mr : graph K (fun i => real (r i)) ∈ M) :
    ∃ (z : V → Set ℕ) (g : V → V), graph K (fun i => real (z i)) ∈ M ∧
      ∀ i ∈ K, Payload M (z i) (f i) (g i) (r i) := by
  obtain ⟨p,mp,fn,pick⟩ := choice
  let c := applyGraph (graph K f)
  let u (i : V) := asReal (applyGraph (graph K fun j => real (r j)) i)
  have tc : Endomap M c := fun ti => (Term.param mf).app ti h (fun _ _ => graph.fn _ _)
  have tu : Endomap M (fun i => real (u i)) := fun ti =>
    ((Term.param mr).app ti h (fun _ _ => graph.fn _ _)).toReal h
  let D (i : V) := options M (c i) (u i)
  have td : Endomap M D := fun ti => options_term h (tc ti) (tu ti)
  let z (i : V) := asReal (applyGraph p (D i))
  have mz : graph K (fun i => real (z i)) ∈ M :=
    graph_of_term h k.1 (((Term.param mp).app (td (first M 0)) h (fun _ _ => fn)).toReal h)
  have ex (i : V) (hi : i ∈ K) : ∃ g ∈ M, Payload M (z i) (f i) g (r i) := by
    have ci : c i = f i := graph.apply f hi
    have ui : u i = r i := by simp only [u,graph.apply _ hi,asReal_real]
    have m := h.transitive k.1 hi
    have ec := bound i hi
    have ri : r i ∈ reals M := ui ▸ (show u i ∈ reals M from tu.closed m)
    obtain ⟨t,mt,g,mg,e⟩ := payload_exists h (h.transitive k.1 ec) (k.2.1.mem ec)
      (k.2.2.2 _ ec) ri
    have mem : real t ∈ D i := by
      apply ZFSet.mem_sep.mpr
      refine ⟨mem_family.mpr mt,g,mg,?_⟩
      rw [ci,ui,asReal_real]
      exact e
    have hit := pick _ (td.closed m) (fun _ a => (ZFSet.mem_sep.mp a).1) ⟨real t,mem⟩
    rw [← ci,← ui]
    exact (ZFSet.mem_sep.mp hit).2
  choose! g _ e using ex
  exact ⟨z,g,mz,e⟩

end Book

/-- The short well-order in the continuum hypothesis supplies all choices
used here. No additional choice principle is needed. -/
theorem book_exists (h : TransitiveZF M) (k : FirstUncountable M K)
    (ch : ContinuumHypothesis M) (mf : graph K f ∈ M) (bound : ∀ i ∈ K, f i ∈ K) :
    ∃ (r z : V → Set ℕ) (g : V → V), graph K (fun i => real (z i)) ∈ M ∧
      (∀ i ∈ K, Payload M (z i) (f i) (g i) (r i)) ∧
      ∀ X ∈ reals M, ∃ i ∈ K, r i = X := by
  have choice := ch.2.orders.realChoice h
  obtain ⟨L,ml,short⟩ := ch.2
  obtain ⟨a,ma,onto⟩ := Book.enumerate h k (reals_mem h) ml short
  let r (i : V) := asReal (applyGraph (graph K a) i)
  have mr : graph K (fun i => real (r i)) ∈ M :=
    Book.graph_of_term h k.1
      (((Term.param ma).app (first M 0) h (fun _ _ => graph.fn _ _)).toReal h)
  obtain ⟨z,g,mz,e⟩ := Book.select h k choice mf bound mr
  refine ⟨r,z,g,mz,e,fun X hx => ?_⟩
  obtain ⟨i,hi,eq⟩ := onto _ (mem_family.mpr hx)
  exact ⟨i,hi,by simp only [r,graph.apply _ hi,eq,asReal_real]⟩

end Idempotent_Ultrafilters.Universe.Tower
