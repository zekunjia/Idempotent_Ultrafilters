module

public import Idempotent_Ultrafilters.MahloReflection

/-!
# A common exhaustion for all smaller cuts

Choose the predecessor levels once in the ambient universe. For every
smaller inaccessible cut the levels indexed below its height exhaust
exactly that cut. Witnesses to definable relations can be bounded by
moving to a higher level, uniformly and internally.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Hierarchy Tower

variable {M D : Set V} {K d C : V} {u : V → V} {R : V → V → Prop}

namespace LimitStage

/-- Inverse to the index map on predecessor layers. -/
theorem levels (s : LimitStage M K d) (hc : InternalChoice M) :
    ∃ u : V → V, Endomap M u ∧ ∀ i ∈ K, Layer M (u i) ∧ layerIndex (u i) = i := by
  have h := s.ambient
  obtain ⟨g,mg,hg⟩ := s.layer.index_graph h
  obtain ⟨u,tu,sel⟩ := hc.select_definable h s.limit.mem
    (P := fun i T => ZFSet.pair T i ∈ g)
    ((Term.param mg).relation (first M 1) (first M 0).weaken h) (by
      intro i hi
      obtain ⟨T,ht,hl,eq⟩ := s.layer.index_onto h (s.index.symm ▸ hi)
      exact ⟨T,hl.mem h,(hg _ _).mpr ⟨ht,hl,eq⟩⟩)
  exact ⟨u,tu,fun i hi => ((hg _ _).mp (sel i hi)).2⟩

theorem mem_union_iff (s : LimitStage M K d)
    (level : ∀ i ∈ K, Layer M (u i) ∧ layerIndex (u i) = i) (x : V) :
    x ∈ ZFSet.sUnion d ↔ ∃ i ∈ K, x ∈ u i := by
  constructor
  · intro hx
    obtain ⟨T,ht,hl,p⟩ := s.layer.predecessor s.ambient hx
    have hi : layerIndex T ∈ K := s.index ▸ hl.index_strict s.ambient ht
    obtain ⟨l,eq⟩ := level _ hi
    exact ⟨_,hi,(l.index_injective hl s.ambient eq).symm ▸ p⟩
  · rintro ⟨i,hi,p⟩
    obtain ⟨l,eq⟩ := level i hi
    have ua := (l.index_iff s.layer s.ambient).mp (by rwa [eq,s.index])
    exact ZFSet.mem_sUnion.mpr ⟨_,ua,p⟩

private theorem higher {i j : V} (s : LimitStage M K d)
    (club : Club K C) (hi : i ∈ K) (hj : j ∈ K) :
    ∃ a ∈ C, i ∈ a ∧ j ∈ a := by
  have ok := s.limit.ordinal
  rcases (ok.mem hi).subset_total (ok.mem hj) with le | le
  · obtain ⟨a,ha,p⟩ := club.cofinal j hj
    exact ⟨_,ha,(ok.mem hi).mem_of_subset_of_mem (ok.mem (club.subset ha)) le p,p⟩
  · obtain ⟨a,ha,p⟩ := club.cofinal i hi
    exact ⟨_,ha,p,(ok.mem hj).mem_of_subset_of_mem (ok.mem (club.subset ha)) le p⟩

private def Captures (d C : V) (u : V → V) (R : V → V → Prop) (i j : V) : Prop :=
  j ∈ C ∧ i ∈ j ∧ ∀ x ∈ u i, (∃ y ∈ ZFSet.sUnion d, R x y) → ∃ y ∈ u j, R x y

private theorem captures_def (s : LimitStage M K d) (mc : C ∈ M)
    (tu : Endomap M u) (hr : Definable M (fun v : Env 2 => R (v 1) (v 0))) :
    Definable M (fun v : Env 2 => Captures d C u R (v 1) (v 0)) := by
  have h := s.ambient
  have i := (first M 0).weaken
  have j := first M 1
  unfold Captures
  apply (j.mem (Term.param mc)).and
  apply (i.mem j).and
  apply ball h (tu i)
  have r := hr.reindex (Fin.cons (0 : Fin 4) (fun _ : Fin 1 => 1))
  have a : Definable M (fun v : Env 3 => ∃ y ∈ ZFSet.sUnion d, R (v 0) y) := by
    apply bex h (Term.param s.inside)
    exact r
  apply a.imp
  apply bex h (tu j.weaken)
  exact r

theorem witness_bounds (s : LimitStage M K d) (hc : InternalChoice M)
    (mc : C ∈ M) (club : Club K C) (tu : Endomap M u)
    (level : ∀ i ∈ K, Layer M (u i) ∧ layerIndex (u i) = i)
    (hr : Definable M (fun v : Env 2 => R (v 1) (v 0))) :
    ∃ F ∈ M, Functional F ∧ ∀ i ∈ K, applyGraph F i ∈ C ∧ i ∈ applyGraph F i ∧
      ∀ x ∈ u i, (∃ y ∈ ZFSet.sUnion d, R x y) → ∃ y ∈ u (applyGraph F i), R x y := by
  have h := s.ambient
  have total : ∀ i ∈ K, ∃ j ∈ M, Captures d C u R i j := by
    intro i hi
    obtain ⟨l,eq⟩ := level i hi
    have uid : u i ∈ d := (l.index_iff s.layer h).mp (by rwa [eq,s.index])
    obtain ⟨B,hb,b⟩ := s.witnesses (s.predecessor uid l) hr
    obtain ⟨k,hk,p⟩ := (s.mem_union_iff level _).mp hb
    obtain ⟨j,hj,ij,kj⟩ := s.higher club hi hk
    obtain ⟨l',eq'⟩ := level j (club.subset hj)
    obtain ⟨l'',eq''⟩ := level k hk
    have kj' : u k ∈ u j := (l''.index_iff l' h).mp (by rwa [eq'',eq'])
    refine ⟨_,h.transitive mc hj,hj,ij,fun x hx hit => ?_⟩
    obtain ⟨y,hy,py⟩ := b x hx hit
    exact ⟨y,l'.transitive h kj' (l''.transitive h p hy),py⟩
  obtain ⟨f,tf,sel⟩ := hc.select_definable h s.limit.mem
    (P := Captures d C u R) (s.captures_def mc tu hr) total
  obtain ⟨F,mf,fn,edge⟩ := tf.graph h s.limit.mem
  refine ⟨F,mf,fn,fun i hi => ?_⟩
  rw [fn.apply_eq (edge i hi)]
  exact sel i hi

end LimitStage

end Idempotent_Ultrafilters.Universe
