module

public import Idempotent_Ultrafilters.MassLedgerRecoveryFast
public import Idempotent_Ultrafilters.MassLedgerPattern

/-! # Reconstructing the entire generic from its coordinate assignment -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Model

open ForcingName Set Filter

variable {N W : Set V} (d : Model N) {G : Set d.stage.P}

/-- All ground conditions use one table of approximations. Separation in
the larger model uses only this table and the given assignment. -/
theorem recover_of_atoms (h : TransitiveZF W) (inc : N ⊆ W)
    (hg : d.stage.site.GroundGeneric G) {y : V} (my : y ∈ W)
    (bits : ∀ a ∈ coords N d.B, a ∈ y ↔ d.stage.Hit G (d.atom a)) :
    d.stage.site.labels G ∈ W := by
  let S := d.stage.site
  have seq : Endomap N (fun s => omegaGraph (d.approx s)) := by
    intro k s hs
    apply Term.graph_by d.model
    exact d.approx_term hs.weaken ((first N k).num d.model)
  obtain ⟨T,mt,f,graph⟩ := seq.graph d.model S.inside
  let ok (x : V) := ∃ k : ℕ, ∀ n ≥ k, d.Accepts y (readAt (applyGraph T x) n)
  have defn : Definable W fun u : Env 1 => ok (u 0) := by
    apply exNat h
    apply allNat h
    have n := (first W 2).num h
    have a := (Term.param (inc mt)).app (first W 0) h (fun _ _ => f)
    exact (Diagonal.le ((first W 1).num h).lift n).imp
      (d.accepts_def h inc my (a.weaken.weaken.readAt n h))
  have code (p : d.stage.P) : ok (S.code p) ↔ p ∈ G := by
    have e : d.stage.Event (S.code p) := ⟨(d.stage.unpack p).mem,(d.stage.unpack p).stream⟩
    rw [← d.stage.hit_code hg p,d.hit_approx hg e,eventually_atTop]
    simp only [ok,f.apply_eq (graph _ (S.point p)),readAt_graph]
    exact exists_congr fun k => forall_congr' fun n => forall_congr' fun _ =>
      (d.hit_cylinder hg bits (d.approx_mem e n)).symm
  obtain ⟨D,md,eq⟩ := defn.separate h (inc S.inside)
  suffices S.labels G = D by rwa [this]
  ext x
  rw [Site.labels,ZFSet.mem_range,eq]
  constructor
  · rintro ⟨⟨p,hp⟩,rfl⟩
    exact ⟨S.point p,(code p).mpr hp⟩
  rintro ⟨mx,ex⟩
  obtain ⟨p,rfl⟩ := (S.elements _).mp mx
  exact ⟨⟨p,(code p).mp ex⟩,rfl⟩

/-- Under agreement of the translated answers only the seed and one
answer column are needed. No enumeration of the coordinates is required. -/
theorem recover (h : TransitiveZF W) (inc : N ⊆ W) (hg : d.stage.site.GroundGeneric G)
    (seed : {i | d.stage.Hit G (d.atom (nat i))} ∈ reals W)
    (answers : ZFSet.sep (fun a => d.stage.Hit G (d.atom (ZFSet.pair ∅ a))) d.B ∈ W)
    (same : ∀ g ∈ masks N, ∀ a ∈ d.B, d.stage.Hit G (d.atom (ZFSet.pair g a)) ↔
      d.stage.Hit G (d.atom (ZFSet.pair ∅ a))) : d.stage.site.labels G ∈ W := by
  let X := {i | d.stage.Hit G (d.atom (nat i))}
  let Y := ZFSet.sep (fun a => d.stage.Hit G (d.atom (ZFSet.pair ∅ a))) d.B
  have my : real X ∪ ZFSet.prod (masks N) Y ∈ W :=
    ((Term.param (mem_reals.mp seed)).join
      ((Term.param (inc (masks_mem d.model))).product (Term.param answers) h) h).closed
        Fin.elim0 (fun i => Fin.elim0 i)
  apply d.recover_of_atoms h inc hg my
  intro a ha
  rw [ZFSet.mem_union]
  rcases mem_coords.mp ha with ⟨i,rfl⟩|⟨g,hg,t,ht,rfl⟩
  · have no : nat i ∉ ZFSet.prod (masks N) Y := by
      intro e
      obtain ⟨g,_,t,_,eq⟩ := ZFSet.mem_prod.mp e
      exact pair_not_omega g t (eq ▸ nat_mem_omega i)
    rw [or_iff_left no,mem_real]
    rfl
  · have no : ZFSet.pair g t ∉ real X := fun e => pair_not_omega _ _ (real_subset_omega X e)
    rw [or_iff_right no,ZFSet.pair_mem_prod,and_iff_right hg,show t ∈ Y ↔ _ from ZFSet.mem_sep,
      and_iff_right ht]
    exact (same g hg t ht).symm

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Model
