module

public import Idempotent_Ultrafilters.RelFill
public import Idempotent_Ultrafilters.RelSimulation
public import Idempotent_Ultrafilters.RegularRows

/-! # Stability under fixing coordinates off a large set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

open Selective (fill fill_mono)
variable {D w x : Set ℕ}

theorem Seq.patch (hf : Seq M f) (h : TransitiveZF M) (hd : D ∈ reals M) (hw : w ∈ reals M) :
    Seq M fun i => patchTest M D w (f i) := by
  apply asSeq h
  exact patchTest_term h (D := fun _ => D) (w := fun _ => w)
    (Term.param hd) (Term.param hw) (hf.term h ((first M 0).num h))

theorem patch_mem_iff (h : TransitiveZF M) (hv : IsUF M v) (hd : D ∈ v)
    (hw : w ∈ reals M) (hx : x ∈ reals M) : fill D w x ∈ v ↔ x ∈ v :=
  hv.agree hd (fill_mem h (hv.subset hd) hw hx) hx fun i hi => by simp [fill,hi]

theorem Limits.patch (hl : Limits M p r f) (h : TransitiveZF M)
    (hd : D ∈ reals M) (hw : w ∈ reals M) :
    Limits M p (patchTest M D w r) (fun i => patchTest M D w (f i)) := by
  intro x hx
  simpa only [patchTest,mem_ofPred_eq,hx,true_and] using hl _ (fill_mem h hd hw hx)

theorem Increasing.patch (hm : Increasing M u) (h : TransitiveZF M)
    (hd : D ∈ reals M) (hw : w ∈ reals M) : Increasing M (patchTest M D w u) :=
  fun _ ha _ hb sub e => ⟨hb,hm _ (fill_mem h hd hw ha) _
    (fill_mem h hd hw hb) (fill_mono D w sub) e.2⟩

theorem Finitary.patch (ht : Finitary M u) (h : TransitiveZF M)
    (hd : D ∈ reals M) (hw : w ∈ reals M) : Finitary M (patchTest M D w u) := by
  obtain ⟨k,hk⟩ := ht
  refine ⟨k,fun A ha B hb eq => and_congr (iff_of_true ha hb)
    (hk _ (fill_mem h hd hw ha) _ (fill_mem h hd hw hb) ?_)⟩
  intro i hi
  simp [fill,eq i hi]

theorem Computed.patch (hu : Computed M p u) (h : TransitiveZF M)
    (hd : D ∈ reals M) (hw : w ∈ reals M) : Computed M p (patchTest M D w u) := by
  induction hu with
  | leaf hr ht hm => exact .leaf (patchTest_mem h hd hw hr) (ht.patch h hd hw) (hm.patch h hd hw)
  | node hr hf e _ ih =>
    exact .node (patchTest_mem h hd hw hr) (hf.patch h hd hw) (e.patch h hd hw) ih

theorem patch_nested {E a : Set ℕ} (h : TransitiveZF M)
    (he : E ∈ reals M) (hw : w ∈ reals M) :
    patchTest M (E ∩ D) (fill D a w) u = patchTest M E w (patchTest M D a u) := by
  ext z
  change (_ ∧ fill _ _ _ ∈ u) ↔ (_ ∧ _ ∧ fill D a (fill E w z) ∈ u)
  rw [Selective.fill_nested]
  exact ⟨fun e => ⟨e.1,fill_mem h he hw e.1,e.2⟩,fun e => ⟨e.1,e.2.2⟩⟩

theorem no_subpatch {a : Set ℕ} (h : TransitiveZF M) (hv : IsUF M v)
    (hn : ∀ D ∈ v, ∀ w ∈ reals M, patchTest M D w u ≠ v)
    (hd : D ∈ v) (ma : a ∈ reals M) :
    ∀ E ∈ v, ∀ w ∈ reals M, patchTest M E w (patchTest M D a u) ≠ v := by
  intro E he w mw eq
  apply hn (E ∩ D) (hv.inter he hd) _ (fill_mem h (hv.subset hd) ma mw)
  rw [patch_nested h (hv.subset he) mw,eq]

end Idempotent_Ultrafilters.Universe.Rel
