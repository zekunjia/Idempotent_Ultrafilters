module

public import Idempotent_Ultrafilters.RawMinimal
public import Idempotent_Ultrafilters.RawGeneric
public import Idempotent_Ultrafilters.UniverseSmall

/-! # Ground tables for all reals of a generic extension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

def TableReads (U T A : V) := ∀ i ∈ ZFSet.omega, i ∈ A ↔ ∃ p ∈ U, ZFSet.pair p i ∈ T

theorem table_reads_def (h : TransitiveZF M) {U : V} (hu : U ∈ M)
    {k : ℕ} {t a : Env k → V} (ht : Term M t) (ha : Term M a) :
    Definable M (fun v => TableReads U (t v) (a v)) := by
  unfold TableReads
  apply Tower.ball h (Term.param h.infinity)
  have i := first M k
  apply (i.mem ha.weaken).iff
  apply Tower.bex h (Term.param hu)
  exact ht.weaken.weaken.relation (first M (k+1)) i.weaken h

theorem Site.ground_table {P : Type} [Preorder P] (S : Site M P)
    (h : TransitiveZF M) {G : Set P} (hg : S.GroundGeneric G) {A : V} (ha : A ∈ S.ext G) :
    ∃ T ∈ M, (∀ z ∈ T, ∃ u ∈ S.carrier, ∃ i ∈ ZFSet.omega, ZFSet.pair u i = z) ∧
      TableReads (S.labels G) T A := by
  obtain ⟨x,hx,rfl⟩ := (S.mem_ext G A).mp ha
  obtain ⟨T,ht,et⟩ := relation_set h S.inside h.infinity
    (R := fun p i => S.memberAt p (S.standard i) x)
    (S.memberAt_def h (first M 1) (S.standard_term h (first M 0).weaken) (Term.param hx))
  refine ⟨T,ht,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,i,hi,_,e⟩ := (et _).mp hz
    exact ⟨p,hp,i,hi,e⟩
  · intro i hi
    have hs := S.standard_mem h (h.transitive h.infinity hi)
    have e := S.atomic_mem_truth hg.1 (S.meets h hg) hs hx
    rw [S.standard_value hg.1.inhabited] at e
    rw [e]
    constructor
    · rintro ⟨p,hp,hd⟩
      exact ⟨S.code p,ZFSet.mem_range.mpr ⟨⟨p,hp⟩,rfl⟩,
        (et _).mpr ⟨_,S.point p,_,hi,(S.member_iff h hs hx p).mpr hd,rfl⟩⟩
    · rintro ⟨u,hu,he⟩
      obtain ⟨⟨p,hp⟩,rfl⟩ := ZFSet.mem_range.mp hu
      obtain ⟨v,_,j,_,hd,eq⟩ := (et _).mp he
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      exact ⟨p,hp,(S.member_iff h hs hx p).mp hd⟩

end Idempotent_Ultrafilters.Universe
