module

public import Idempotent_Ultrafilters.UniverseZFAxiomsConverse
public import Idempotent_Ultrafilters.FragmentCH
public import Idempotent_Ultrafilters.FragmentWitness

/-! # Extensions of the membership theory by closed sentences -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {K : V}

def Theory.adjoin (T : Theory) (p : Formula 0) : Theory
  | 0 => insert p (T 0)
  | n+1 => T (n+1)

variable {T : Theory} {p : Formula 0}

theorem Theory.adjoin_iff : (T.adjoin p).Holds M ↔ T.Holds M ∧ p.sat M Fin.elim0 := by
  constructor
  · intro h
    refine ⟨?_,h 0 p (Or.inl rfl) _ (fun i => Fin.elim0 i)⟩
    intro n q a
    cases n with
    | zero => exact h 0 q (Or.inr a)
    | succ n => exact h _ q a
  · rintro ⟨t,s⟩ n q a v m
    cases n with
    | zero =>
      rcases a with rfl | a
      · rwa [Subsingleton.elim v Fin.elim0]
      exact t 0 _ a _ m
    | succ n => exact t _ _ a _ m

namespace Sentences

open Fragment

noncomputable def ac : Formula 0 := Classical.choose choice_sentence
noncomputable def dc : Formula 0 := Classical.choose dc_sentence
noncomputable def ch : Formula 0 := Classical.choose ch_sentence
noncomputable def nuf : Formula 0 := Classical.choose free_sentence
noncomputable def iuf : Formula 0 := Classical.choose idempotent_sentence
noncomputable def avoidance : Formula 0 := Classical.choose witness_sentence_zf

theorem ac_iff (h : TransitiveZF M) : ac.sat M Fin.elim0 ↔ InternalChoice M :=
  (Classical.choose_spec choice_sentence M h).symm

theorem dc_iff (h : TransitiveZF M) : dc.sat M Fin.elim0 ↔ DependentChoice M :=
  (Classical.choose_spec dc_sentence M h).symm

theorem ch_iff (h : TransitiveZF M) : ch.sat M Fin.elim0 ↔ ContinuumHypothesis M :=
  (Classical.choose_spec ch_sentence M h).symm

theorem nuf_iff (h : TransitiveZF M) : nuf.sat M Fin.elim0 ↔ HasFree M :=
  (Classical.choose_spec free_sentence M h).symm

theorem iuf_iff (h : TransitiveZF M) : iuf.sat M Fin.elim0 ↔ HasIdempotent M :=
  (Classical.choose_spec idempotent_sentence M h).symm

theorem avoidance_iff_zf (h : TransitiveZF M) :
    avoidance.sat M Fin.elim0 ↔ HasWitness M :=
  (Classical.choose_spec witness_sentence_zf M h).symm

theorem avoidance_iff (h : TransitiveZF M) (d : DependentChoice M) :
    avoidance.sat M Fin.elim0 ↔ HasWitness M := by
  let _ := d
  exact avoidance_iff_zf h

end Sentences

open Sentences

noncomputable def zfc : Theory := zf.adjoin ac
noncomputable def zfdc : Theory := zf.adjoin dc

theorem zfc_holds (h : TransitiveZF M) (c : InternalChoice M) : zfc.Holds M :=
  Theory.adjoin_iff.mpr ⟨zf_holds h,(ac_iff h).mpr c⟩

theorem zfdc_holds (h : TransitiveZF M) (d : DependentChoice M) : zfdc.Holds M :=
  Theory.adjoin_iff.mpr ⟨zf_holds h,(dc_iff h).mpr d⟩

theorem zfc_iff (tr : Fragment.Down M) :
    zfc.Holds M ↔ TransitiveZF M ∧ InternalChoice M := by
  refine ⟨fun t => ?_,fun ⟨z,c⟩ => zfc_holds z c⟩
  obtain ⟨t,s⟩ := Theory.adjoin_iff.mp t
  have z := (zf_iff (M := M) (fun hx hy => tr hx hy)).mp t
  exact ⟨z,(ac_iff z).mp s⟩

theorem zfdc_iff (tr : Fragment.Down M) :
    zfdc.Holds M ↔ TransitiveZF M ∧ DependentChoice M := by
  refine ⟨fun t => ?_,fun ⟨z,c⟩ => zfdc_holds z c⟩
  obtain ⟨t,s⟩ := Theory.adjoin_iff.mp t
  have z := (zf_iff (M := M) (fun hx hy => tr hx hy)).mp t
  exact ⟨z,(dc_iff z).mp s⟩

end Idempotent_Ultrafilters.Universe
