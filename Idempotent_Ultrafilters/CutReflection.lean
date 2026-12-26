module

public import Idempotent_Ultrafilters.CutReflectionBase

/-!
# Reflection to an initial segment of the collapse

Iterate the small witness bounds by dependent choice inside the ambient
universe. The sequence belongs to the inner universe by closure at ω.
Every finite condition on its supremum is already supported at a single
stage and all its queries have witnesses bounded by the following stage.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.InaccessibleCut.Reflection

open ForcingName Collapse

variable {M D : Set V} {K R d a b : V} {s : ℕ → V}

theorem path (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hd : d ∈ M) (he : ∀ y, y ∈ d ↔ y ∈ D) (hr : R ∈ M) :
    ∃ s : ℕ → V, omegaGraph s ∈ D ∧ (∀ n, s n ∈ K) ∧
      ∀ n, Step M K d R (s n) (s (n+1)) := by
  obtain ⟨J,hj,hj'⟩ := relation_set h e.height e.height (R := Step M K d R)
    (step_test h e.height hd hr (first M 1) (Term.var M 1))
  have hser : Serial K J := by
    intro x hx
    obtain ⟨y,hy,p⟩ := serial e h hc hd he hr hx
    exact ⟨y,hy,(hj' _).mpr ⟨x,hx,y,hy,p,rfl⟩⟩
  have hzero : (∅ : V) ∈ K := (e.ordinals _).mpr ⟨e.core.empty,ZFSet.isOrdinal_empty⟩
  obtain ⟨s,hs,_,hm,hstep⟩ :=
    hc.dependentChoice h _ e.height _ hj hser _ hzero
  refine ⟨s,?_,hm,?_⟩
  · apply e.closed _ e.core.infinity _ hs
    · intro x y z hy hz
      obtain ⟨i,hi⟩ := mem_omegaGraph.mp hy
      obtain ⟨j,hj⟩ := mem_omegaGraph.mp hz
      obtain ⟨ei,yi⟩ := ZFSet.pair_inj.mp hi
      obtain ⟨ej,zj⟩ := ZFSet.pair_inj.mp hj
      exact yi.symm.trans ((congrArg s (nat_inj (ei.trans ej.symm))).trans zj)
    · intro z hz
      obtain ⟨i,rfl⟩ := mem_omegaGraph.mp hz
      exact ⟨_,nat_mem_omega i,_,((e.ordinals _).mp (hm i)).1,rfl⟩
  · intro n
    obtain ⟨x,_,y,_,p,eq⟩ := (hj' _).mp (hstep n)
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact p

noncomputable def limit (s : ℕ → V) := ZFSet.sUnion (ZFSet.range s)

theorem mem_limit {x : V} : x ∈ limit s ↔ ∃ i, x ∈ s i := by
  rw [limit,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨z,hz,hx⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨i,hx⟩
  · rintro ⟨i,hx⟩
    exact ⟨_,ZFSet.mem_range.mpr ⟨i,rfl⟩,hx⟩

theorem limit_in (e : InaccessibleCut M D K) (hs : omegaGraph s ∈ D)
    (hm : ∀ i, s i ∈ K) : limit s ∈ K := by
  apply (e.ordinals _).mpr
  refine ⟨e.core.unions _ (Fusion.range_mem e.core hs),?_⟩
  apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
  constructor
  · intro y hy z hz
    obtain ⟨i,hi⟩ := mem_limit.mp hy
    exact mem_limit.mpr ⟨i,(e.ordinal.mem (hm i)).mem_trans hz hi⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_limit.mp hy
    exact (e.ordinal.mem (hm i)).mem hi

theorem widen {z : V} (h : a ⊆ b) (hz : Row a z) : Row b z := by
  obtain ⟨X,hx,r⟩ := hz
  exact ⟨X,h hx,r⟩

theorem stage (hs : ∀ i j, i ≤ j → s i ⊆ s j) (p : Condition (limit s)) :
    ∃ i, ∀ z ∈ p.val, Row (s i) z := by
  have aux (A : Set V) (hf : A.Finite) (hr : ∀ z ∈ A, Row (limit s) z) :
      ∃ i, ∀ z ∈ A, Row (s i) z := by
    induction A, hf using Set.Finite.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert z A _ _ ih =>
      obtain ⟨X,hx,hz⟩ := hr z (Or.inl rfl)
      obtain ⟨i,hi⟩ := mem_limit.mp hx
      obtain ⟨j,hj⟩ := ih (fun w hw => hr w (Or.inr hw))
      refine ⟨max i j,?_⟩
      rintro w (rfl|hw)
      · exact ⟨X,hs i _ (le_max_left _ _) hi,hz⟩
      · exact widen (hs j _ (le_max_right _ _)) (hj _ hw)
  exact aux _ p.fin p.row

end Idempotent_Ultrafilters.Universe.InaccessibleCut.Reflection

namespace Idempotent_Ultrafilters.Universe.InaccessibleCut

open ForcingName Reflection

variable {M D : Set V} {K : V}

theorem reflect (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    {R : V} (hr : R ∈ M) :
    ∃ a ∈ K, ∀ p : Collapse.Condition a, ∀ n : ℕ,
      (∃ y ∈ D, ZFSet.pair (ZFSet.pair p.val (nat n)) y ∈ R) →
      ∃ y ∈ D, ZFSet.pair (ZFSet.pair p.val (nat n)) y ∈ R ∧
        (∀ z ∈ y, Collapse.Row K z → Collapse.Row a z) ∧ (y.IsOrdinal → y ∈ a) := by
  obtain ⟨d,hd,he⟩ := e.internal
  obtain ⟨s,hs,hm,hstep⟩ := path e h hc hd he hr
  have ha := limit_in e hs hm
  have inc (i j : ℕ) (hij : i ≤ j) : s i ⊆ s j := by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ hx => hx
    | succ j _ ih =>
      exact fun _ hx => (e.ordinal.mem (hm (j+1))).subset_of_mem (hstep j).1 (ih hx)
  refine ⟨limit s,ha,?_⟩
  rintro p n ⟨y,hy,edge⟩
  obtain ⟨i,rows⟩ := stage inc p
  have hp := p.mem h (h.transitive e.height ha)
  obtain ⟨u,hu,r,hrows,ho⟩ := (hstep i).2 _ hp p.fin p.graph rows _ (nat_mem_omega n)
    ⟨y,(he y).mpr hy,edge⟩
  have sub : s (i+1) ⊆ limit s := fun _ hx => mem_limit.mpr ⟨i+1,hx⟩
  exact ⟨u,(he u).mp hu,r,fun z hz k => widen sub (hrows z hz k),fun k => sub (ho k)⟩

end Idempotent_Ultrafilters.Universe.InaccessibleCut
