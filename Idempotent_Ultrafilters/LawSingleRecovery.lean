module

public import Idempotent_Ultrafilters.LawSingleBorel

/-! # Recovering the generic from one column of a complete presentation

Every positive condition can be used as a constant row. Consequently,
to reconstruct the whole filter it suffices to read the zeroth column.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set Words

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}
  {d : System N W v R} {s : ℕ → Member d.B} {G : Set d.stage.P}

theorem Complete.code_hits (f : d.Complete s) (hg : d.stage.site.GroundGeneric G)
    (p : d.stage.P) :
    p ∈ G ↔ ∃ i, d.stage.Hit G (row N (coords N d.H) (s i).val 0) ∧
      d.stage.site.refines (row N (coords N d.H) (s i).val 0) (d.stage.site.code p) := by
  rw [← d.stage.hit_code hg p]
  have ep := (d.observed p).event
  have er (i) := (Visible.row d (s i) 0).event
  constructor
  · intro hit
    obtain ⟨a,ha,e⟩ := rows_exact d.model d.choice d.universe_mem d.hered d.labels_mem
      d.charge d.full (fun _ => d.stage.site.code p) (constant_mem d.model ep.1) (fun _ => ep)
    obtain ⟨i,t⟩ := f ⟨a,ha⟩
    have both := t 0
    change Below d.w (row N (coords N d.H) a 0) _ ∧
      Below d.w _ (row N (coords N d.H) a 0) at both
    rw [e] at both
    exact ⟨i,hit.mono ep (er i) both.1,
      (below_iff d.model d.stage.alg d.charge (er i).2 ep.2).mp both.2⟩
  rintro ⟨i,h,b⟩
  exact h.mono (er i) ep ((below_iff d.model d.stage.alg d.charge (er i).2 ep.2).mpr b)

theorem Complete.recover (f : d.Complete s) (h : TransitiveZF W) (inc : N ⊆ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W) (hg : d.stage.site.GroundGeneric G)
    {Z : Set ℕ} (mz : Z ∈ reals W)
    (e : ∀ i, i ∈ Z ↔ d.stage.Hit G (row N (coords N d.H) (s i).val 0)) :
    d.stage.site.labels G ∈ W := by
  let S := d.stage.site
  let E (a b : V) := S.refines (row N (coords N d.H) a 0) b
  have defn : Definable N fun q : Env 2 => E (q 0) (q 1) :=
    S.test (row_term d.model (Term.param (coords_mem d.model d.universe_mem)) (first N 1)
      (m := fun _ => 0) (Term.param (nat_mem_model d.model 0))) (Term.var N (1 : Fin 2))
  obtain ⟨B,mb,b⟩ := relation_set d.model d.labels_mem S.inside (R := E) defn
  have rel (p : d.stage.P) (i : ℕ) :
      ZFSet.pair (s i).val (S.code p) ∈ B ↔ E (s i).val (S.code p) := by
    rw [b]
    constructor
    · rintro ⟨_,_,_,_,ok,r⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp r
      exact ok
    exact fun ok => ⟨_,(s i).property,_,S.point p,ok,rfl⟩
  have r : Definable W fun u : Env 1 => ∃ i ∈ real Z,
      ZFSet.pair (readAt (omegaGraph fun j => (s j).val) (num i)) (u 0) ∈ B := by
    apply Tower.bex h (Term.param (mem_reals.mp mz))
    exact (Term.param (inc mb)).relation
      ((Term.param ms).readAt ((first W 1).num h) h) (first W 0).weaken h
  obtain ⟨D,md,ed⟩ := r.separate h (inc S.inside)
  suffices eq : S.labels G = D by rwa [eq]
  ext x
  rw [Site.labels,ZFSet.mem_range,ed]
  constructor
  · rintro ⟨⟨p,hp⟩,rfl⟩
    obtain ⟨i,hit,ref⟩ := (f.code_hits hg p).mp hp
    refine ⟨S.point p,_,mem_real.mpr ((e i).mpr hit),?_⟩
    rw [num_nat,readAt_graph]
    exact (rel p i).mpr ref
  rintro ⟨mx,u,mu,z⟩
  obtain ⟨p,rfl⟩ := (S.elements x).mp mx
  obtain ⟨i,hi,rfl⟩ := mem_real_iff.mp mu
  rw [num_nat,readAt_graph] at z
  exact ⟨⟨p,(f.code_hits hg p).mpr ⟨i,(e i).mp hi,(rel p i).mp z⟩⟩,rfl⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
