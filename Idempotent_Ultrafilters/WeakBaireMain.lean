module

public import Idempotent_Ultrafilters.WeakBaireFamily
public import Idempotent_Ultrafilters.WeakBaireLookup

/-! # A disjoint Baire code family from one satisfaction table

A fixed primitive recursive program reindexes any satisfaction table
for the given parameter. All queries, including nonstandard ones, share
one family of dense requirements. No choice of a satisfaction functional
and no transfer of extensional identities of programs are required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} (d : Weak C) [C.SyntaxLaws] [C.DomainLaws]

theorem baire_from_one (ht : C.SatAll) :
    ∃ p : PRCode 1, ∀ B T, C.Clauses (source C B) T → d.Represents p B T := by
  let _ := d.graphs
  obtain ⟨p,codes⟩ := d.track_codes
  refine ⟨p,fun B T h => ?_⟩
  have m : Numeric C [N] (fun e => source C B e.2) := Numeric.zero (Poly.read B Poly.last)
  obtain ⟨q,hq⟩ := seed_turn (C := C)
  have a : Numeric C [N] (fun e => Op.initial C (seed B) e.2) :=
    (run_numeric d.projects m m q).congr fun _ => hq B _ _
  obtain ⟨O,o,t⟩ := C.update.lift.iterate d.projects ht.iterations a
  obtain ⟨pos,neg,req⟩ := codes B T O h o t
  have u := Op.sections_up d.projects o t (seed_up B)
  have v (i) : C.Up (positive C O i) := u _ _
  unfold Represents ThreeTrack
  rw [pos,neg,req]
  refine ⟨v,fun _ => C.avoid_up _,fun i => (demands_dense u i).1,
    fun _ => C.decision_dense _,fun _ w e g => g w (C.prefix_refl _) e,
    fun i => (demands_dense u i).2,fun X j i => ?_⟩
  have eq := positive_iff ht d.projects o t u j i
  refine ⟨eq,fun no yes => ?_⟩
  obtain ⟨w,_,b,c⟩ := ((eq.mpr yes).inter no (v i) (C.avoid_up _))
  exact c w (C.prefix_refl w) b

theorem family_from_one (ht : C.SatAll) :
    ∃ p : PRCode 1, ∀ B, ∃ T Y, C.Bits T ∧ C.Clauses (source C B) T ∧ C.Bits Y ∧
      (∀ i, C.read Y i = C.read T (d.M.unary p i)) ∧
      ThreeTrack B (field C Y 0) (field C Y 1) (field C Y 2) := by
  obtain ⟨p,h⟩ := d.baire_from_one ht
  refine ⟨p,fun B => ?_⟩
  obtain ⟨T,b,c⟩ := ht B
  obtain ⟨Y,hY⟩ := (h B T c).family b
  exact ⟨T,Y,b,c,hY⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
