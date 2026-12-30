module

public import Idempotent_Ultrafilters.FullTypeIdempotence
public import Idempotent_Ultrafilters.FullTypeTheory
public import Idempotent_Ultrafilters.UniverseGround

/-! # Nonderivability with full comprehension and dependent choice at every finite type -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.FullType

open ForcingName Higher.Lambda
open scoped Classical

noncomputable section

variable {M : Set V} {k : ℕ} {Γ Δ : Ctx} {σ τ : Ty}


theorem not_provable (h : TransitiveZF M) (hd : DependentChoice M) (a : HasFree M)
    (b : ¬ HasIdempotent M) : ¬ Provable implication := by
  intro d
  have e := d.sound h hd implication_unindexed
  exact b ((sat_iuf h).mp (e ((sat_nuf h).mpr a)))

/-- Assume a countable transitive model of ZFC with a strongly inaccessible
cardinal. In the all-finite-type combinatory calculus, even with all instances
of comprehension and both pointed and whole-history dependent choice,
the existence of a free ultrafilter does not prove the existence of a free
idempotent ultrafilter. -/
theorem not_provable_of_ground (e : zfcInaccessible.HasCTM) : ¬ Provable implication := by
  obtain ⟨M,_,c,d,t⟩ := e
  obtain ⟨h,a,_,r⟩ := (zfcInaccessible_iff d).mp t
  obtain ⟨_,_,_,_,_,p,_⟩ := r.separation_pair h c a
  exact not_provable p.lower p.dependent ⟨_,p.contains,p.free⟩ p.no_idempotent

end

end Idempotent_Ultrafilters.Universe.FullType
