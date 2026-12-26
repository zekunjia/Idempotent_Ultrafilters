module

public import Idempotent_Ultrafilters.RelRegular
public import Idempotent_Ultrafilters.RelBoxDense

/-! # Two simultaneous local points in each of countably many tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set
open Selective (Near)
open scoped symmDiff

variable {M : Set V} {v : Mixed.Family} {g : ℕ → Mixed.Family} {A : Set ℕ}

theorem both_local (h : TransitiveZF M) (hc : InternalChoice M) (hv : IsUF M v)
    (hg : Seq M g) (hr : ∀ i, Regular M v (g i)) (ha : A ∈ reals M) :
    ∃ z ∈ reals M, ∀ i, Local M v (g i) z ∧ Local M v (g i) (z ∆ A) := by
  let P (i : ℕ) (z : Set ℕ) := Local M v (g i) z ∧ Local M v (g i) (z ∆ A)
  have test : Definable M fun e : Env 2 => P (num (e 0)) (asReal (e 1)) := by
    have t := hg.term h ((first M 1).num h)
    have z := (Term.var M (1 : Fin 2)).toReal h
    have a : RealTerm M (fun _ : Env 2 => A) := Term.param ha
    exact (local_def h hv t z).and (local_def h hv t (symm_term h z a))
  apply dense_box h hc hv (P := P) test
  intro i Q
  obtain ⟨x,mx,hx,hl⟩ := hr i _ Q.large Q.x Q.hx
  obtain ⟨E,he,hE⟩ := hl.transport
  obtain ⟨y,my,hy,hly⟩ := hr i _ (hv.inter he Q.large) (x ∆ A) (symm_real h mx ha)
  obtain ⟨F,hf,hF⟩ := hly.transport
  have hz := hy.xor (Near.refl _ A)
  rw [symmDiff_symmDiff_cancel_right] at hz
  let R : Box M v := ⟨F ∩ (E ∩ Q.D),hv.inter hf (hv.inter he Q.large),
    y ∆ A,Q.y,symm_real h my ha,Q.hy⟩
  refine ⟨R,⟨fun _ e => e.2.2,hx.trans (hz.mono inter_subset_right),Near.refl _ _⟩,?_⟩
  intro z mz he'
  have h' := he'.xor (Near.refl _ A)
  change Near R.D ((y ∆ A) ∆ A) (z ∆ A) at h'
  rw [symmDiff_symmDiff_cancel_right] at h'
  exact ⟨(hE z mz ((hz.mono inter_subset_left).trans (he'.mono (fun _ t => t.2.1)))).1,
    (hF _ (symm_real h mz ha) (h'.mono inter_subset_left)).1⟩

end Idempotent_Ultrafilters.Universe.Rel
