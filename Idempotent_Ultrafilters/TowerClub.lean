module

public import Idempotent_Ultrafilters.TowerRecursion
public import Idempotent_Ultrafilters.CollapseModels
public import Idempotent_Ultrafilters.UniverseSmallUnion
public import Idempotent_Ultrafilters.UniverseTrackDiagonal

/-!
# Internal continuous enumerations of closed unbounded sets

In a transitive model of ZF with dependent choice, no internal sequence
of length below the first uncountable ordinal is cofinal in that ordinal.
Thus taking the least club point above the preceding values always succeeds.
At a nonzero limit index, closedness prevents the least choice from jumping
over the supremum of the earlier values.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName

variable {M : Set V} {K C i T : V} {f : V → V}

/-- Applied only to ordinals. The nonzero condition rules out the empty stage. -/
def NonzeroLimit (i : V) := i ≠ ∅ ∧ ∀ t ∈ i, ∃ j ∈ i, t ∈ j

structure Club (K C : V) : Prop where
  subset : C ⊆ K
  cofinal : ∀ t ∈ K, ∃ y ∈ C, t ∈ y
  closed : ∀ a ∈ K, NonzeroLimit a → (∀ t ∈ a, ∃ y ∈ C, y ∈ a ∧ t ∈ y) → a ∈ C

structure ClubEnumeration (K C : V) (f : V → V) : Prop where
  mem : ∀ i ∈ K, f i ∈ C
  strict : ∀ i ∈ K, ∀ j ∈ i, f j ∈ f i
  cofinal : ∀ t ∈ K, ∃ i ∈ K, t ∈ f i
  continuous : ∀ i ∈ K, NonzeroLimit i → ∀ t ∈ f i, ∃ j ∈ i, t ∈ f j
  onto : ∀ y ∈ C, ∃ i ∈ K, f i = y

theorem graph.restrict (h : TransitiveZF M) (mg : graph K f ∈ M)
    (mi : i ∈ M) (sub : i ⊆ K) : graph i f ∈ M := by
  have d := (Term.param mg).app (first M 0) h (fun _ _ => graph.fn K f)
  obtain ⟨U,mu,eu⟩ := d.graph_mem h mi
  have e : U = graph i f := by
    ext z
    rw [eu,graph_mem_iff]
    exact exists_congr fun j => and_congr_right fun hj => by rw [graph.apply f (sub hj)]
  exact e ▸ mu

/-- The map may leave K on later inputs. Only the values before i
are used in the countable union. -/
theorem bounded_prefix (h : TransitiveZF M) (dc : DependentChoice M)
    (first : FirstUncountable M K) (mg : graph K f ∈ M) (hi : i ∈ K)
    (prior : ∀ j ∈ i, f j ∈ K) : ∃ t ∈ K, ∀ j ∈ i, f j ⊆ t := by
  obtain ⟨g,m,fn,cover⟩ := first.2.2.2 _ hi
  have mi := graph.restrict h mg (h.transitive first.1 hi) (first.2.1.subset_of_mem hi)
  let s := fun n => applyGraph (graph i f) (applyGraph g (nat n))
  have ms : omegaGraph s ∈ M := by
    apply omegaGraph_of_term h
    have x := (Term.param m).app ((Universe.first M 0).num h) h (fun _ _ => fn)
    exact (Term.param mi).app x h (fun _ _ => graph.fn i f)
  have sm (n : ℕ) : SmallSet M (s n) := by
    let j := applyGraph g (nat n)
    by_cases hj : j ∈ i
    · have e : s n = f j := graph.apply f hj
      rw [e]
      exact first.2.2.2 _ (prior j hj)
    · have ne : ¬ ∃ y, ZFSet.pair j y ∈ graph i f :=
        fun ⟨_,hy⟩ => hj (pair_mem_graph.mp hy).1
      have e : s n = ∅ := dite_eq_right ne
      rw [e]
      exact SmallSet.empty h
  obtain ⟨F,mF,funF,hit⟩ := SmallSet.union h dc ms sm
  by_contra no
  apply first.2.2.1
  refine ⟨F,mF,funF,fun t ht => hit _ ?_⟩
  have move : ∃ j ∈ i, t ∈ f j := by
    by_contra fail
    exact no ⟨t,ht,fun j hj =>
      ((first.2.1.mem ht).notMem_iff_subset (first.2.1.mem (prior j hj))).mp
        (fun e => fail ⟨j,hj,e⟩)⟩
  obtain ⟨j,hj,lt⟩ := move
  obtain ⟨n,hn⟩ := cover j hj
  have e : s n = f j := by simp only [s,fn.apply_eq hn,graph.apply f hj]
  exact ZFSet.mem_sUnion.mpr ⟨_,ZFSet.mem_range.mpr ⟨n,e⟩,lt⟩

namespace Club

private def Above (C i T y : V) :=
  y ∈ C ∧ ∀ j ∈ i, ∀ x ∈ C, ZFSet.pair j x ∈ T → x ∈ y

/-- The second disjunct gives totality even on malformed histories. -/
private def Next (C i T y : V) :=
  (Above C i T y ∧ ∀ z ∈ C, Above C i T z → y ⊆ z) ∨
    (y = ∅ ∧ ¬ ∃ z ∈ C, Above C i T z)

private theorem above_def (h : TransitiveZF M) (mc : C ∈ M)
    {k : ℕ} {i t y : Env k → V} (hi : Term M i) (ht : Term M t) (hy : Term M y) :
    Definable M fun v => Above C (i v) (t v) (y v) := by
  apply (hy.mem (Term.param mc)).and
  apply ball h hi
  apply ball h (Term.param mc)
  have x := first M (k+1)
  exact (ht.weaken.weaken.relation (first M k).weaken x h).imp (x.mem hy.weaken.weaken)

private theorem next_def (h : TransitiveZF M) (mc : C ∈ M) :
    Definable M fun v : Env 3 => Next C (v 0) (v 1) (v 2) := by
  have i := first M 2
  have t := (first M 1).weaken
  have y := (first M 0).weaken.weaken
  have z := first M 3
  have d := above_def h mc i.weaken t.weaken z
  unfold Next
  apply Definable.or
  · apply (above_def h mc i t y).and
    apply ball h (Term.param mc)
    exact d.imp (sub h y.weaken z)
  · apply (y.eq (Term.param h.empty)).and
    apply Definable.neg
    exact bex h (Term.param mc) _ d

private theorem total (c : Club K C) (h : TransitiveZF M) (ok : K.IsOrdinal) (mc : C ∈ M)
    (i T : V) : ∃! y, y ∈ M ∧ Next C i T y := by
  by_cases some : ∃ z ∈ C, Above C i T z
  · obtain ⟨y,⟨hy,p⟩,min⟩ := ZFSet.mem_wf.has_min {z | z ∈ C ∧ Above C i T z} some
    have least (z) (hz : z ∈ C) (q : Above C i T z) : y ⊆ z :=
      ((ok.mem (c.subset hz)).notMem_iff_subset (ok.mem (c.subset hy))).mp (min z ⟨hz,q⟩)
    refine ⟨y,⟨h.transitive mc hy,Or.inl ⟨p,least⟩⟩,?_⟩
    rintro z ⟨_,⟨q,l⟩|⟨_,ne⟩⟩
    · exact ZFSet.ext fun x => ⟨fun e => l y hy p e,fun e => least z q.1 q e⟩
    · exact (ne some).elim
  · refine ⟨∅,⟨h.empty,Or.inr ⟨rfl,some⟩⟩,?_⟩
    rintro z ⟨_,⟨q,_⟩|⟨e,_⟩⟩
    · exact (some ⟨z,q.1,q⟩).elim
    · exact e

private theorem continuous_of_least (c : Club K C) (ok : K.IsOrdinal)
    (mem : ∀ i ∈ K, f i ∈ C) (strict : ∀ i ∈ K, ∀ j ∈ i, f j ∈ f i)
    (least : ∀ i ∈ K, ∀ y ∈ C, (∀ j ∈ i, f j ∈ y) → f i ⊆ y)
    (hi : i ∈ K) (lim : NonzeroLimit i) : ∀ t ∈ f i, ∃ j ∈ i, t ∈ f j := by
  intro t ht
  by_contra fail
  let miss := {b : V | b ∈ f i ∧ ¬ ∃ j ∈ i, b ∈ f j}
  obtain ⟨a,⟨ha,gap⟩,min⟩ := ZFSet.mem_wf.has_min miss ⟨t,ht,fail⟩
  have fia := ok.mem (c.subset (mem i hi))
  have ma := ok.mem_trans ha (c.subset (mem i hi))
  have earlier (j) (hj : j ∈ i) : f j ∈ a := by
    obtain ⟨k,hk,jk⟩ := lim.2 j hj
    have mk := ok.mem_trans hk hi
    have sub := ((ok.mem ma).notMem_iff_subset (ok.mem (c.subset (mem k mk)))).mp
      (fun e => gap ⟨k,hk,e⟩)
    exact sub (strict k mk j jk)
  have hit (b) (hb : b ∈ a) : ∃ y ∈ C, y ∈ a ∧ b ∈ y := by
    have e : ∃ j ∈ i, b ∈ f j := by
      by_contra ne
      exact min b ⟨fia.mem_trans hb ha,ne⟩ hb
    obtain ⟨j,hj,p⟩ := e
    exact ⟨_,mem j (ok.mem_trans hj hi),earlier j hj,p⟩
  have la : NonzeroLimit a := by
    refine ⟨?_,fun b hb => ?_⟩
    · intro e
      apply lim.1
      exact (ZFSet.eq_empty _).mpr fun j hj => ZFSet.notMem_empty _ (e ▸ earlier j hj)
    · obtain ⟨y,_,hy,p⟩ := hit b hb
      exact ⟨y,hy,p⟩
  exact ZFSet.mem_irrefl a (least i hi _ (c.closed a ma la hit) earlier ha)

/-- The club is needed only in the model carrying out the recursion.
The resulting function enumerates every club point, not just a subclub. -/
theorem enumerate (c : Club K C) (h : TransitiveZF M) (dc : DependentChoice M)
    (first : FirstUncountable M K) (mc : C ∈ M) :
    ∃ f : V → V, graph K f ∈ M ∧ ClubEnumeration K C f := by
  have ok := first.2.1
  obtain ⟨f,mg,eq⟩ := recursion h first.1 ok (P := Next C) (next_def h mc)
    (fun i _ T _ => c.total h ok mc i T)
  have progress (i) (hi : i ∈ K) : f i ∈ C ∧ ∀ j ∈ i, f j ∈ f i := by
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      have prev (j) (hj : j ∈ i) := (ih j hj (ok.mem_trans hj hi)).1
      obtain ⟨t,ht,bound⟩ := bounded_prefix h dc first mg hi (fun j hj => c.subset (prev j hj))
      obtain ⟨y,hy,ty⟩ := c.cofinal t ht
      have p : Above C i (graph i f) y := by
        refine ⟨hy,fun j hj x hx e => ?_⟩
        rw [← (pair_mem_graph.mp e).2]
        exact (ok.mem (c.subset (prev j hj))).mem_of_subset_of_mem
          (ok.mem (c.subset hy)) (bound j hj) ty
      have a := ((eq i hi).resolve_right (fun e => e.2 ⟨y,hy,p⟩)).1
      exact ⟨a.1,fun j hj => a.2 j hj _ (prev j hj) (pair_mem_graph.mpr ⟨hj,rfl⟩)⟩
  have mem (i) (hi : i ∈ K) := (progress i hi).1
  have strict (i) (hi : i ∈ K) := (progress i hi).2
  have least (i) (hi : i ∈ K) (y) (hy : y ∈ C) (p : ∀ j ∈ i, f j ∈ y) : f i ⊆ y := by
    have above : Above C i (graph i f) y :=
      ⟨hy,fun j hj _ _ e => (pair_mem_graph.mp e).2 ▸ p j hj⟩
    exact ((eq i hi).resolve_right (fun e => e.2 ⟨y,hy,above⟩)).2 y hy above
  have dom (i) (hi : i ∈ K) : i ⊆ f i := by
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      intro j hj
      have mj := ok.mem_trans hj hi
      exact (ok.mem mj).mem_of_subset_of_mem (ok.mem (c.subset (mem i hi)))
        (ih j hj mj) (strict i hi j hj)
  have unbounded (t) (ht : t ∈ K) : ∃ i ∈ K, t ∈ f i := by
    obtain ⟨i,hi,e⟩ := c.cofinal t ht
    exact ⟨_,c.subset hi,dom i (c.subset hi) e⟩
  refine ⟨f,mg,mem,strict,unbounded,fun _ hi => c.continuous_of_least ok mem strict least hi,?_⟩
  intro y hy
  by_contra miss
  have below (i) (hi : i ∈ K) : f i ∈ y := by
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      have l := least i hi y hy (fun j hj => ih j hj (ok.mem_trans hj hi))
      exact ((ok.mem (c.subset (mem i hi))).eq_or_mem_of_subset (ok.mem (c.subset hy)) l)
        |>.resolve_left fun e => miss ⟨i,hi,e⟩
  obtain ⟨i,hi,e⟩ := unbounded y (c.subset hy)
  exact ZFSet.mem_asymm e (below i hi)

end Club

end Idempotent_Ultrafilters.Universe.Tower
