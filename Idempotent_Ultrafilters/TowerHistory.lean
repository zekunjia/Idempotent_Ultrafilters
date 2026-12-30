module

public import Idempotent_Ultrafilters.TowerBase
public import Idempotent_Ultrafilters.TowerRows
public import Idempotent_Ultrafilters.TowerStep
public import Idempotent_Ultrafilters.LeastRealModel

/-! # The same transfinite recursion, first from a book and then from a filter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName Set

noncomputable section


variable {M N : Set V} {K C E : V} {f g : V → V} {r z Y : V → Set ℕ}

def history (f g : V → V) (r Y : V → Set ℕ) (i : V) :=
  graph i (fun j => state (f j) (g j) (r j) (Y j))

theorem history.before {i : V} (h : TransitiveZF M) (mk : K ∈ M) (ok : K.IsOrdinal)
    (u : history f g r Y K ∈ M) (hi : i ∈ K) : history f g r Y i ∈ M :=
  graph.restrict h u (h.transitive mk hi) (ok.subset_of_mem hi)

theorem write (h : TransitiveZF M) (mk : K ∈ M) (ok : K.IsOrdinal) (me : E ∈ M)
    (book : graph K (fun i => real (z i)) ∈ M)
    (valid : ∀ i ∈ K, Payload M (z i) (f i) (g i) (r i)) :
    ∃ Y, history f g r Y K ∈ M ∧
      ∀ i ∈ K, Y i = act (base E (history f g r Y i)) (z i) (r i) := by
  let code := fun i => real (z i)
  let P := fun i T y => DefaultStep M (base E T) (asReal (applyGraph (graph K code) i)) y
  have d : Definable M (fun v : Env 3 => P (v 0) (v 1) (v 2)) :=
    defaultStep_def h (base_term h (Term.param me) (first M 1).weaken)
      (((Term.param book).app (first M 2) h (fun _ _ => graph.fn K code)).toReal h)
      (first M 0).weaken.weaken
  obtain ⟨w,mw,e⟩ := recursion h mk ok d (fun _ _ _ _ => Step.total h _ _)
  let Y := fun i => act (base E (graph i w)) (z i) (r i)
  have eq (i) (hi : i ∈ K) : w i = state (f i) (g i) (r i) (Y i) := by
    have step := e _ hi
    unfold P at step
    rw [graph.apply code hi,show code i = real (z i) from rfl,asReal_real] at step
    have mx := base_mem h me (graph.restrict h mw (h.transitive mk hi) (ok.subset_of_mem hi))
    exact step.eq_of_step h mx ((valid i hi).step _)
  refine ⟨Y,by unfold history; rwa [← graph.congr eq],fun i hi => ?_⟩
  have pre : graph i w = history f g r Y i := graph.congr (fun j hj => eq _ (ok.mem_trans hj hi))
  rw [← pre]

theorem read {p : Mixed.Family} (h : TransitiveZF M) (n : RealModel M N)
    (mk : K ∈ M) (ok : K.IsOrdinal) (me : E ∈ N)
    (valid : ∀ i ∈ K, Payload M (z i) (f i) (g i) (r i)) (u : history f g r Y K ∈ M)
    (eq : ∀ i ∈ K, Y i = act (base E (history f g r Y i)) (z i) (r i))
    (mp : family p ∈ N) (free : Mixed.FreeOn (reals M) p) (contains : ∀ i ∈ K, Y i ∈ p) :
    history f g r Y K ∈ N := by
  let P := fun (_ : V) T y => Step N (base E T) (FilterCoding.decode (base E T) p) y
  have b := base_term n.zf (Term.param me) (first N 1).weaken
  have d : Definable N (fun v : Env 3 => P (v 0) (v 1) (v 2)) :=
    step_def n.zf b (FilterCoding.decode_term n.zf b (Term.param mp))
      (first N 0).weaken.weaken
  have rule (i) (hi : i ∈ K) :
      P i (history f g r Y i) (state (f i) (g i) (r i) (Y i)) := by
    have a := (valid i hi).descend h n.zf n.sub n.same n.ord
    have mx := base_mem h (n.sub me) (history.before h mk ok u hi)
    have hit := contains i hi
    rw [eq _ hi] at hit
    have hy := free.upward hit (FilterCoding.Y_mem h mx (valid i hi).mz)
      (thin_subset _ _)
    unfold P
    rw [FilterCoding.decode_eq h mx free hy,eq _ hi]
    exact a.step _
  apply graph_mem n.zf ((n.ord K ok).mpr mk) ok d _ _ rule
  · exact fun _ _ _ _ _ _ _ _ e e' => Step.unique e e'
  · intro i hi
    have mx := base_mem h (n.sub me) (history.before h mk ok u hi)
    exact Step.mem (rule i hi) n.zf (by rwa [n.same])

theorem descending (ok : K.IsOrdinal) (club : Club K C) (e : ClubEnumeration K C f)
    (pr : Proper E) (ladders : ∀ c ∈ C, NonzeroLimit c → LadderAt E c)
    (valid : ∀ i ∈ K, Payload M (z i) (f i) (g i) (r i))
    (eq : ∀ i ∈ K, Y i = act (base E (history f g r Y i)) (z i) (r i)) :
    ∀ i ∈ K, (Y i).Infinite ∧ ∀ j ∈ i, (Y i \ Y j).Finite := by
  intro i
  induction i using ZFSet.inductionOn with
  | h i ih =>
    intro hi
    obtain ⟨t,u⟩ := e.rows_ready ok club ladders
      (fun a ha => (valid a ha).func) (fun a ha => (valid a ha).cover) r Y i hi
    have dec : Decreasing (history f g r Y i) := by
      constructor
      · intro x hx
        obtain ⟨a,ha,rfl⟩ := graph_mem_iff.mp hx
        rw [pool_state]
        exact (ih _ ha (ok.mem_trans ha hi)).1
      · intro x hx y hy lt
        obtain ⟨a,ha,rfl⟩ := graph_mem_iff.mp hx
        obtain ⟨b,hb,rfl⟩ := graph_mem_iff.mp hy
        rw [pool_state,pool_state]
        rw [ht_state,ht_state] at lt
        have mb := ok.mem_trans hb hi
        exact (ih _ hb mb).2 _ (e.reflect ok (ok.mem_trans ha hi) mb lt)
    obtain ⟨inf,down⟩ := below pr t u dec
    rw [eq i hi]
    refine ⟨act_infinite inf _ _,fun j hj => ?_⟩
    have d := down _ (graph_mem_iff.mpr ⟨j,hj,rfl⟩)
    rw [pool_state] at d
    exact d.subset (sdiff_subset_sdiff (act_subset _ _ _) Subset.rfl)

end

end Idempotent_Ultrafilters.Universe.Tower
