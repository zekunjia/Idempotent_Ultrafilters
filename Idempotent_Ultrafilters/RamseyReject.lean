module

public import Idempotent_Ultrafilters.UniverseBand
public import Idempotent_Ultrafilters.UniverseEnlarge

/-!
# Internally coding rejection on a reservoir

In a countable ground, omission of a real by the interpretation of a name
throughout a cone can be tested on the ground conditions alone. We apply
this to the image of a reservoir under the counting relation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

def Bad (h : TransitiveZF M) (x : V) (D B : Set ℕ) :=
  B ⊆ D ∧ B.Infinite ∧ ∀ G : Set (Reservoir M), Generic G → B ∈ genericFamily G →
    Words.reach (Words.band D) B ∉ readFamily h x G

def Rejected (h : TransitiveZF M) (x : V) (B Y : Set ℕ) :=
  ∀ c ∈ (reservoirSite h).carrier, (asReal c \ B).Finite →
    ¬(reservoirSite h).memberAt c ((reservoirSite h).standard (real Y)) x

theorem rejected_iff (h : TransitiveZF M) (hm : M.Countable) {x : V} (hx : x ∈ M)
    {B Y : Set ℕ} (hb : B ∈ reals M) (hy : Y ∈ reals M) :
    Rejected h x B Y ↔ ∀ G : Set (Reservoir M), Generic G → B ∈ genericFamily G →
      Y ∉ readFamily h x G := by
  let S := reservoirSite h
  constructor
  · rintro hr G hg ⟨p,hp,rfl⟩ he
    obtain ⟨q,hq,hf⟩ := (reservoir_member_iff h hx hy hg).mp he
    obtain ⟨r,_,rp,rq⟩ := hg.1.common hp hq
    have hsub : (asReal (S.code r) \ p.val).Finite := by
      change (asReal (real r.val) \ p.val).Finite
      rw [asReal_real]
      exact rp
    apply hr _ (S.point r) hsub
    have hs := S.standard_mem h (mem_reals.mp hy)
    apply (S.member_iff h hs hx r).mpr
    exact Assertion.stronger _ rq ((S.member_iff h hs hx q).mp hf)
  · intro hr c hc he hf
    obtain ⟨p,rfl⟩ := (S.elements c).mp hc
    obtain ⟨G,hg,hp⟩ := exists_generic hm p
    change (asReal (real p.val) \ B).Finite at he
    rw [asReal_real] at he
    exact hr G hg (hg.contains hp hb he) ((reservoir_member_iff h hx hy hg).mpr ⟨p,hp,hf⟩)

theorem rejected_def (h : TransitiveZF M) {x : V} (hx : x ∈ M) {k : ℕ}
    {b y : Env k → Set ℕ} (hb : RealTerm M b) (hy : RealTerm M y) :
    Definable M (fun v => Rejected h x (b v) (y v)) := by
  let S := reservoirSite h
  unfold Rejected
  apply Tower.ball h (Term.param S.inside)
  exact (almost_def h ((first M k).toReal h) hb.weaken).imp
    (S.memberAt_def h (first M k) (S.standard_term h hy).weaken (Term.param hx)).neg

theorem bad_set (h : TransitiveZF M) (hm : M.Countable) {x : V} (hx : x ∈ M) :
    ∃ R ∈ M, ∀ D ∈ reals M, ∀ B ∈ reals M,
      ZFSet.pair (real D) (real B) ∈ R ↔ Bad h x D B := by
  let P (D B : Set ℕ) :=
    B ⊆ D ∧ B.Infinite ∧ Rejected h x B (Words.reach (Words.band D) B)
  let T (a b : V) := P (asReal a) (asReal b)
  have ht : Definable M (fun v : Env 2 => T (v 0) (v 1)) := by
    have d := (first M 1).toReal h
    have b := (Term.var M (1 : Fin 2)).toReal h
    exact (subsetReal h b d).and ((infinite_def h b).and
      (rejected_def h hx b (reach_term h d b)))
  obtain ⟨R,hR,he⟩ := relation_set h (reals_mem h) (reals_mem h) (R := T) ht
  refine ⟨R,hR,fun D hd B hb => ?_⟩
  have hy : Words.reach (Words.band D) B ∈ reals M := by
    have d : RealTerm M (fun _ : Env 0 => D) := Term.param hd
    have b : RealTerm M (fun _ : Env 0 => B) := Term.param hb
    exact (reach_term h d b).closed Fin.elim0 (fun i => Fin.elim0 i)
  have e : T (real D) (real B) ↔ Bad h x D B := by
    unfold T P Bad
    rw [asReal_real,asReal_real,rejected_iff h hm hx hb hy]
  rw [he,← e]
  constructor
  · rintro ⟨a,_,b,_,ht',eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact ht'
  · exact fun t => ⟨_,mem_family.mpr hd,_,mem_family.mpr hb,t,rfl⟩

end Idempotent_Ultrafilters.Universe
