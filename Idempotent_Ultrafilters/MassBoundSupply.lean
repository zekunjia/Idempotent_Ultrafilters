module

public import Idempotent_Ultrafilters.MassBoundFair

/-! # Simultaneous coupled rows on every infinite outer subreservoir -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set

open MeasureTheory Words

/-- The site of labels and its charge belong to the smaller domain in the
sense of their codes. The probability law is on all their countably many
observations in the ambient universe. -/
structure System (N W : Set V) (v : Mixed.Family) (R : Set ℕ) where
  model : TransitiveZF N
  choice : InternalChoice N
  H : V
  universe_mem : H ∈ N
  hered : ∀ t, t ∈ H ↔ HeredSmall N t
  B : V
  labels_mem : B ∈ N
  sub : B ⊆ H
  w : V → ℝ
  charge : Charge N (world N H) w
  valid : Good N H (family v) B w
  full : ∀ t ∈ H, Ready N H B w t → t ∈ B
  table : ProbabilityMeasure (Board N B)
  reads : Reads N H B w table
  uniform : Simultaneous W R (table.map (side (origin model)))

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

noncomputable def System.law (d : System N W v R) :=
  d.table.map (side (origin d.model))

theorem System.fair (d : System N W v R) (c : Word ↪ ℕ) :
    d.law.map (baseBits c) = Law.fair :=
  d.reads.fair d.model d.universe_mem d.labels_mem d.sub d.charge d.valid c

open Collapse

theorem supply {M D : Set V} {K : V} {G : Set (P K)}
    (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ z ∈ reals W, ∀ C ∈ reals W, C.Infinite →
    ∃ N : Set V, ∃ v : Mixed.Family, ∃ R ∈ reals W,
      Intermediate e h G N ∧ N ⊆ W ∧ z ∈ reals N ∧
      family v ∈ N ∧ SelectiveOn N v ∧ C ∈ v ∧ R ⊆ C ∧ Pseudo v R ∧
      BranchReflection N v R ∧ Nonempty (System N W v R) := by
  intro W z hz C mc ci
  obtain ⟨a,ha,za,_,N,v,R,mR,m,inc,cn,ad,cv,rc,ps,r⟩ :=
    reflecting_reservoir e h hm hc hg z hz C mc ci
  have fv := ad.selective.1
  obtain ⟨H,mh,her,B,mb,sub,w,hw,good,full⟩ := saturated_rows m.zf cn ad.added fv
  obtain ⟨μ,t⟩ := readings m.zf (m.countable hm) mh mb sub hw good
  exact ⟨N,v,R,mR,m,inc,ad.includes za,ad.added,ad.selective,cv,rc,ps,r,
    ⟨⟨m.zf,cn,H,mh,her,B,mb,sub,w,hw,good,full,μ,t,
      t.simultaneous e h hc hg r m inc fv mh mb sub hw good⟩⟩⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
