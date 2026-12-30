module

public import Idempotent_Ultrafilters.FefermanPackSupply
public import Idempotent_Ultrafilters.FefermanPackTable

/-! # Packing every finite trace into one additional subcolumn -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman.Pack

open ForcingName Collapse
open scoped Classical

variable {M : Set V}

set_option synthInstance.maxSize 512

variable {G J : Set (P rows)} {c a : V} {k n d l : ℕ} {h : TransitiveZF M}

/-- Evaluate a real of the new finite stage via a table in the original
ground model. The only parameters used are the old table and a single
finite condition recording the bounded exceptional rectangle. -/
theorem packed_reals (hg : (cohen h).GroundGeneric G) (v : View h G J) (mc : c ∈ M)
    (kc : alphabet k ∉ c) (dc : alphabet d ∉ c)
    (kd : k < d) (da : ∀ i, alphabet i ∈ a → i < d)
    (r : ∀ z, Row rows z → (Seen J z ↔ Seen G (Chart.move (route c k n d l) z)))
    (fa : FiniteV a) (sa : a ⊆ rows) :
    reals (stage h J fa sa) ⊆ labels h G c k (n+1) := by
  obtain ⟨f,hf,e⟩ := early v.generic.1 d l
  have ca : Chart M (inverse c k n d l) :=
    compose_chart (place_chart h mc) (fetch_chart h)
  let S := cohen h
  have ma := stage_mem h fa sa
  obtain ⟨T,_,tabs⟩ := tables h S.inside
  intro X hx
  obtain ⟨t,mt,test⟩ := (atStage_iff h (rows_mem h) v.generic tabs ma sa
    (real_subset_omega X)).mpr (mem_reals.mp hx)
  obtain ⟨s,ms,eq⟩ := convert h ma ((tabs _).mp mt).1 (S.internal h f) ca
  refine ⟨s,ms,fun m => ?_⟩
  rw [← mem_real,test _ (nat_mem_omega m)]
  constructor
  · rintro ⟨q,mq,rowsQ,tq⟩
    obtain ⟨⟨q,hq⟩,rfl⟩ := ZFSet.mem_range.mp mq
    obtain ⟨p,hp,allowed,used⟩ := supply hg.1 kc dc kd da r e hq rowsQ
    exact ⟨p,hp,(eq _ (S.point p) m).mpr ⟨_,S.point q,rowsQ,tq,used⟩,allowed⟩
  · rintro ⟨p,hp,ps,_⟩
    obtain ⟨q,mq,rowsQ,tq,sent⟩ := (eq _ (S.point p) m).mp ps
    obtain ⟨q,rfl⟩ := (S.elements _).mp mq
    have qj : q ∈ J := by
      apply (all_seen v.generic.1 q).mpr
      intro z hz
      have rz := (Collapse.decode rows q).row _ hz
      rcases sent z hz with a|a
      · exact ⟨f,hf,a⟩
      · exact (r z rz).mpr ⟨p,hp,(clause kd _ _ rz).mp a⟩
    exact ⟨_,ZFSet.mem_range.mpr ⟨⟨q,qj⟩,rfl⟩,rowsQ,tq⟩

/-- The spare row need only be outside the fixed block. The block to be
packed can contain the spare row, and the retained condition may use
arbitrary rows. -/
theorem fresh (hg : (cohen h).GroundGeneric G) (hc : block c) (kc : alphabet k ∉ c) :
    Fresh h G c (labels h G c k) (agreement G c k) := by
  intro n a fa sa p hp
  obtain ⟨b,w⟩ := row_bound (hc.1.union fa)
  let d := max (k+1) b
  have kd : k < d := Nat.lt_succ_self k |>.trans_le (le_max_left _ _)
  have bd : b ≤ d := le_max_right _ _
  have dc : alphabet d ∉ c := fun e => (not_lt.mpr bd) (w _ (left_le _ _ e))
  have da : ∀ i, alphabet i ∈ a → i < d :=
    fun i m => (w i (Feferman.right_le _ _ m)).trans_le bd
  obtain ⟨l,pl⟩ := col_bound p
  have mc := stage_mem h hc.1 hc.2
  obtain ⟨J,v,r⟩ := transport hg mc k n d l kd
  obtain ⟨pj,t,ag⟩ := retained hg v r hc.2 kd kc dc hp pl
  exact ⟨J,v,pj,t,ag,packed_reals hg v mc kc dc kd da r fa sa⟩

theorem fresh_row (hg : (cohen h).GroundGeneric G) (hc : block c) :
    ∃ k, alphabet k ∉ c ∧ Fresh h G c (labels h G c k) (agreement G c k) := by
  obtain ⟨k,e⟩ := row_bound hc.1
  have kc : alphabet k ∉ c := fun m => (lt_irrefl k) (e k m)
  exact ⟨k,kc,fresh hg hc kc⟩

end Idempotent_Ultrafilters.Universe.Feferman.Pack
