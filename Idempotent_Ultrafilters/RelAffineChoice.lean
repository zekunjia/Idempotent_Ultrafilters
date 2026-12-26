module

public import Idempotent_Ultrafilters.RelAffine

/-!
# Internal choice of ultrafilter extensions

The predicate of local agreement is a first-order test. The sequence of
extensions can therefore be chosen internally; the designated default
outside the selected set also recovers that set exactly from the sequence.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {v : Mixed.Family} {f : ℕ → Mixed.Family} {H : Set ℕ}

theorem choose_extensions (h : TransitiveZF M) (hc : DependentChoice M)
    (hv : IsUF M v) (hf : Seq M f) (mH : H ∈ reals M)
    (he : ∀ i ∈ H, ∃ g, IsUF M g ∧ g ≠ v ∧ ∀ x ∈ reals M, Local M v (f i) x →
      (x ∈ f i ↔ x ∈ g)) :
    ∃ g, Seq M g ∧ (∀ i, IsUF M (g i)) ∧
      {i | g i ≠ v ∧ ∀ x ∈ reals M, Local M v (f i) x → (x ∈ f i ↔ x ∈ g i)} = H := by
  let P (i : ℕ) (z : V) := (∃ u, family u = z ∧ IsUF M u) ∧
    (i ∈ H ↔ z ≠ family v ∧ ∀ x ∈ reals M, Local M v (f i) x → (x ∈ f i ↔ real x ∈ z))
  have test : Definable M fun e : Env 2 => P (num (e 0)) (e 1) := by
    have z := Term.var M (1 : Fin 2)
    have i := (first M 1).num h
    have t : RealTerm M (fun _ : Env 2 => H) := Term.param mH
    apply (isUF_def h z).and
    apply (FilterTest.digit i t).iff
    apply (z.eq (Term.param hv.internal)).neg.and
    apply FilterTest.forallReal h
    have x := (first M 2).toReal h
    have u := hf.term h i.lift
    apply (local_def h hv u x).imp
    exact ((x.mem u).congr fun _ _ => mem_family).iff (x.mem z.weaken)
  have rows (i : ℕ) : ∃ z ∈ M, P i z := by
    by_cases hi : i ∈ H
    · obtain ⟨u,hu,ne,agree⟩ := he i hi
      exact ⟨_,hu.internal,⟨u,rfl,hu⟩,iff_of_true hi
        ⟨fun e => ne (family_inj e),fun x mx loc => (agree x mx loc).trans mem_family.symm⟩⟩
    · exact ⟨_,hv.internal,⟨v,rfl,hv⟩,iff_of_false hi (fun e => e.1 rfl)⟩
  obtain ⟨s,hs,es⟩ := choose_sequence h hc test rows
  choose g eg ug using fun i => (es i).1
  refine ⟨g,by unfold Seq; rwa [show (fun i => family (g i)) = s from funext eg],ug,?_⟩
  ext i
  simpa only [mem_ofPred_eq,← eg i,family_inj.eq_iff,ne_eq,mem_family] using (es i).2.symm

end Idempotent_Ultrafilters.Universe.Rel
