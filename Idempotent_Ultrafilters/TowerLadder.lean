module

public import Idempotent_Ultrafilters.TowerRequest
public import Idempotent_Ultrafilters.FragmentChoice
public import Idempotent_Ultrafilters.StrongUnionBase

/-! # A constructible table of short cofinal maps

Select maps at *all* heights below the bound admitting a witness in the
constructible universe. The requested set of heights need not belong to
that universe; neither choice nor a well-order is needed in the ambient
model. Every inner model with the same ordinals contains the table.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName RelativeL

variable {M N : Set V} {K C E : V} {k : ℕ}

def CofinalMap (c d l : V) : Prop :=
  Functional l ∧ ∀ t ∈ c, ∃ j ∈ d, ∃ u ∈ c, ZFSet.pair j u ∈ l ∧ t ∈ u

def Short (M : Set V) (c : V) : Prop :=
  ∃ d ∈ c, ∃ l ∈ M, CofinalMap c d l

private def Candidate (M : Set V) (c y : V) : Prop :=
  ∃ d ∈ c, ∃ l ∈ M, y = ZFSet.pair d l ∧ CofinalMap c d l

theorem cofinalMap_def (h : TransitiveZF M) {c d l : Env k → V}
    (hc : Term M c) (hd : Term M d) (hl : Term M l) :
    Definable M (fun v => CofinalMap (c v) (d v) (l v)) := by
  apply (functional_def h hl).and
  apply ball h hc
  apply bex h hd.weaken
  apply bex h hc.weaken.weaken
  have u := first M (k+2)
  exact (hl.weaken.weaken.weaken.relation (first M (k+1)).weaken u h).and
    ((first M k).weaken.weaken.mem u)

theorem short_def (h : TransitiveZF M) {c : Env k → V} (hc : Term M c) :
    Definable M (fun v => Short M (c v)) := by
  unfold Short
  apply bex h hc
  apply Hierarchy.exValue
  exact cofinalMap_def h hc.weaken.weaken (first M k).weaken (first M (k+1))

private theorem candidate_def (h : TransitiveZF M) :
    Definable M (fun v : Env 2 => Candidate M (v 1) (v 0)) := by
  unfold Candidate
  have t := (first M 0).weaken
  apply bex h t
  apply Hierarchy.exValue
  have d := (first M 2).weaken
  have l := first M 3
  exact ((first M 1).weaken.weaken.eq (d.pair l h)).and
    (cofinalMap_def h t.weaken.weaken d l)

private theorem table (h : TransitiveZF M) (choice : InternalChoice M) (mk : K ∈ M) :
    ∃ E ∈ M, Functional E ∧
      (∀ c ∈ K, Short M c → LadderAt E c) ∧
      (∀ w ∈ E, ∃ c ∈ K, ∃ d ∈ c, ∃ l : V, w = ZFSet.pair c (ZFSet.pair d l)) := by
  obtain ⟨A,ma,ea⟩ := (short_def h (first M 0)).separate h mk
  have available (c) (hc : c ∈ A) : ∃ y ∈ M, Candidate M c y := by
    obtain ⟨ck,d,dc,l,ml,a⟩ := (ea c).mp hc
    exact ⟨_,ordered_mem h (h.transitive (h.transitive mk ck) dc) ml,d,dc,l,ml,rfl,a⟩
  obtain ⟨f,tf,sel⟩ := choice.select_definable h ma (candidate_def h) available
  obtain ⟨G,mg,eg⟩ := (tf (first M 0)).graph_mem h ma
  have eq : graph A f = G := ZFSet.ext fun w => graph_mem_iff.trans (eg w).symm
  refine ⟨graph A f,eq.symm ▸ mg,graph.fn _ _,?_,?_⟩
  · intro c ck qc
    have ca := (ea c).mpr ⟨ck,qc⟩
    obtain ⟨d,dc,l,_,e,a⟩ := sel c ca
    exact ⟨d,dc,l,pair_mem_graph.mpr ⟨ca,e⟩,a⟩
  · intro w hw
    obtain ⟨c,ca,rfl⟩ := graph_mem_iff.mp hw
    obtain ⟨d,dc,l,_,e,_⟩ := sel c ca
    exact ⟨c,((ea c).mp ca).1,d,dc,l,congrArg (ZFSet.pair c) e⟩

theorem ladders (h : TransitiveZF M) (mk : K ∈ M) (ok : K.IsOrdinal) :
    ∃ E ∈ build M ∅, Functional E ∧
      (∀ c ∈ K, Short (build M ∅) c → LadderAt E c) ∧
      (∀ w ∈ E, ∃ c ∈ K, ∃ d ∈ c, ∃ l : V, w = ZFSet.pair c (ZFSet.pair d l)) := by
  have tr : (∅ : V).IsTransitive := by intro _ e; simp at e
  have z := build_zf h h.empty tr
  exact table z (Fragment.constructible_choice z (Fragment.constructible_fixed h))
    (ordinals h tr mk ok)

theorem ladders_on (h : TransitiveZF M) (mk : K ∈ M) (ok : K.IsOrdinal)
    (s : C ⊆ K) (a : ∀ c ∈ C, Short (build M ∅) c) :
    ∃ E ∈ build M ∅, Functional E ∧ ∀ c ∈ C, LadderAt E c := by
  obtain ⟨E,m,f,t,_⟩ := ladders h mk ok
  exact ⟨E,m,f,fun c hc => t c (s hc) (a c hc)⟩

theorem ladder_mem (n : RealModel M N) (m : E ∈ build M ∅) : E ∈ N :=
  minimal n.zf n.zf.empty (fun a ma oa => (n.ord a oa).mpr ma) m

end Idempotent_Ultrafilters.Universe.Tower
