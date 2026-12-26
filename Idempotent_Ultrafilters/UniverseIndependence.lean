module

public import Idempotent_Ultrafilters.SeparationTriple
public import Idempotent_Ultrafilters.UniverseSentences

/-! # Separation and independence in classical first-order deduction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {K : V}

open Sentences ZFSyntax

/-- Already a transitive ZF universe gives a countermodel to the
existence assertion, by passing to its constructible inner model. -/
theorem not_provable_avoidance (h : TransitiveZF M) :
    ¬ Provable zfc avoidance ∧ (zfc.adjoin avoidance.neg).Consistent := by
  obtain ⟨z,c,_,_,n⟩ := constructible_countermodel h
  have bad := mt (avoidance_iff z (c.dependentChoice z)).mp n
  exact ⟨not_provable_of_countermodel z (zfc_holds z c) bad,
    ((Theory.adjoin_iff (p := avoidance.neg)).mpr ⟨zfc_holds z c,bad⟩).consistent z⟩

variable {A B : Set V} {U : Mixed.Family}

theorem SeparationPair.separates (p : SeparationPair A B U) :
    ¬ Provable zfdc (implies nuf iuf) ∧
      ¬ Provable (zfdc.adjoin nuf) iuf ∧
      ((zfdc.adjoin nuf).adjoin iuf.neg).Consistent := by
  have t := zfdc_holds p.lower p.dependent
  have free := (nuf_iff p.lower).mpr ⟨U,p.contains,p.free⟩
  have bad := mt (iuf_iff p.lower).mp p.no_idempotent
  have u := Theory.adjoin_iff.mpr ⟨t,free⟩
  exact ⟨not_provable_of_countermodel p.lower t
    (fun e => bad ((sat_implies nuf iuf _).mp e free)),
    not_provable_of_countermodel p.lower u bad,
    ((Theory.adjoin_iff (p := iuf.neg)).mpr ⟨u,bad⟩).consistent p.lower⟩

theorem SeparationPair.positive (p : SeparationPair A B U) :
    ¬ Provable zfc avoidance.neg ∧ ¬ Provable (zfc.adjoin ch) avoidance.neg ∧
      ((zfc.adjoin ch).adjoin avoidance).Consistent := by
  have t := zfc_holds p.upper p.choice
  have u := Theory.adjoin_iff.mpr ⟨t,(ch_iff p.upper).mpr p.continuum⟩
  have good := (avoidance_iff p.upper (p.choice.dependentChoice p.upper)).mpr p.witness
  exact ⟨not_provable_neg_of_model p.upper t good,not_provable_neg_of_model p.upper u good,
    (Theory.adjoin_iff.mpr ⟨u,good⟩).consistent p.upper⟩

/-- One countable transitive ground model supplies all the countermodels.
There is no inference here from the mere consistency of its theory. -/
theorem StrongLimit.independence (e : StrongLimit M K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) :
    ¬ Provable zfdc (implies nuf iuf) ∧
      ¬ Provable zfc avoidance ∧ ¬ Provable zfc avoidance.neg := by
  obtain ⟨_,_,_,_,_,p,_⟩ := e.separation_pair h hm hc
  exact ⟨p.separates.1,(not_provable_avoidance h).1,p.positive.1⟩

end Idempotent_Ultrafilters.Universe
