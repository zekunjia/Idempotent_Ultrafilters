module

public import Idempotent_Ultrafilters.MassRelocate
public import Idempotent_Ultrafilters.TransferExtraEnumeration

/-! # Applying an internal label selector to an outer sequence -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {N W : Set V}

/-- An internally defined function sends outer sequences in a fixed
ground set to outer sequences.  The sequence itself need not be in the
ground model. -/
theorem Endomap.outer_sequence (hn : TransitiveZF N) (h : TransitiveZF W) (inc : N ⊆ W)
    {A : V} (ma : A ∈ N) {u : V → V} (du : Endomap N u)
    {f : ℕ → V} (mf : omegaGraph f ∈ W) (inside : ∀ i, f i ∈ A) :
    omegaGraph (fun i => u (f i)) ∈ W := by
  obtain ⟨g,mg,single,ap⟩ := du.graph hn ma
  have eq : (fun i => applyGraph g (f i)) = (fun i => u (f i)) :=
    funext fun i => single.apply_eq (ap _ (inside i))
  rw [← eq]
  exact omegaGraph_of_term h ((Term.param (inc mg)).app
    (Diagonal.term h mf ((first W 0).num h)) h (fun _ _ => single))

namespace Mass.FiniteSearch.System

variable {v : Mixed.Family} {R : Set ℕ} (d : System N W v R)

noncomputable def relocation (p : V) : V :=
  d.name (omegaGraph fun m => omegaGraph fun i =>
    inverse (world N d.H) (turn N d.H (leftPart p))
      (readAt (row N (coords N d.H) (rightPart p) m) i))

theorem relocation_internal : Endomap N d.relocation := by
  intro k p hp
  apply d.name_term
  apply Term.graph_by d.model
  apply Term.graph_by d.model
  have i := (first N (k+1)).num d.model
  have m := ((first N k).num d.model).lift
  have a := hp.weaken.weaken
  have row' := row_term d.model (Term.param (coords_mem d.model d.universe_mem))
    (a.rightPart d.model) m
  exact inverse_turn_term d.model d.universe_mem (a.leftPart d.model) (row'.readAt i d.model)

theorem relocation_eq (g : Member (masks N)) (a : Member d.B) :
    d.relocation (ZFSet.pair g.val a.val) = (d.relocate g a).val := by
  simp only [relocation,leftPart_pair,rightPart_pair]
  rfl

theorem relocate_sequence (h : TransitiveZF W) (inc : N ⊆ W)
    (g : ℕ → Member (masks N) × Member d.B)
    (mg : omegaGraph (fun i => ZFSet.pair (g i).1.val (g i).2.val) ∈ W) :
    omegaGraph (fun i => (d.relocate (g i).1 (g i).2).val) ∈ W := by
  have prod : ZFSet.prod (masks N) d.B ∈ N :=
    ((Term.param (masks_mem d.model)).product (Term.param d.labels_mem) d.model).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  have r := Endomap.outer_sequence d.model h inc prod d.relocation_internal mg
    (fun i => ZFSet.pair_mem_prod.mpr ⟨(g i).1.property,(g i).2.property⟩)
  simpa only [d.relocation_eq] using r

end Mass.FiniteSearch.System

end Idempotent_Ultrafilters.Universe
