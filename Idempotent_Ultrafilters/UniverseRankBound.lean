module

public import Idempotent_Ultrafilters.CollapseLocal

/-!
# Internal ordinal ranks for well-founded relations on the naturals

Work with candidate bounds below an ordinal K. The least closed relation
records exactly the bounds whose predecessors can be assigned strictly
smaller bounds. The graph of the least available bound on each row is
internal, even before we know that each row is covered. Thus boundedness
for partial graphs suffices to prove totality by well-founded induction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {W : Set V} {K R U : V}

namespace RankBound

private def Step (R U x y : V) : Prop :=
  ∀ j ∈ ZFSet.omega, ZFSet.pair j x ∈ R → ∃ a ∈ y, ZFSet.pair j a ∈ U

private def Closed (K R U : V) : Prop :=
  ∀ x ∈ ZFSet.omega, ∀ y ∈ K, Step R U x y → ZFSet.pair x y ∈ U

private theorem step_mono {T x y : V} (sub : U ⊆ T) (hs : Step R U x y) :
    Step R T x y := by
  intro j hj e
  obtain ⟨a,ha,he⟩ := hs j hj e
  exact ⟨a,ha,sub he⟩

private theorem step_def (h : TransitiveZF W) (hr : R ∈ W)
    {k : ℕ} {u x y : Env k → V} (hu : Term W u) (hx : Term W x) (hy : Term W y) :
    Definable W (fun v => Step R (u v) (x v) (y v)) := by
  unfold Step
  apply Tower.ball h (Term.param h.infinity)
  have j := first W k
  apply ((Term.param hr).relation j hx.weaken h).imp
  apply Tower.bex h hy.weaken
  exact hu.weaken.weaken.relation j.weaken (first W (k+1)) h

private theorem closed_def (h : TransitiveZF W) (hk : K ∈ W) (hr : R ∈ W)
    {k : ℕ} {u : Env k → V} (hu : Term W u) :
    Definable W (fun v => Closed K R (u v)) := by
  unfold Closed
  apply Tower.ball h (Term.param h.infinity)
  apply Tower.ball h (Term.param hk)
  have x := (first W k).weaken
  have y := first W (k+1)
  exact (step_def h hr hu.weaken.weaken x y).imp (hu.weaken.weaken.relation x y h)

private theorem fixed (h : TransitiveZF W) (hk : K ∈ W) (hr : R ∈ W) :
    ∃ U ∈ W, ∀ x ∈ ZFSet.omega, ∀ y ∈ K, ZFSet.pair x y ∈ U ↔ Step R U x y := by
  let P (x y : V) := ∀ T ∈ W, Closed K R T → ZFSet.pair x y ∈ T
  have d : Definable W (fun v : Env 2 => P (v 0) (v 1)) := by
    unfold P
    apply Hierarchy.allValue
    have t := first W 2
    exact (closed_def h hk hr t).imp (t.relation (first W 1).weaken
      (first W 0).weaken.weaken h)
  obtain ⟨U,hu,eu⟩ := relation_set h h.infinity hk (R := P) d
  have sub {T : V} (ht : T ∈ W) (ht' : Closed K R T) : U ⊆ T := by
    intro z hz
    obtain ⟨x,_,y,_,pe,rfl⟩ := (eu _).mp hz
    exact pe T ht ht'
  have cu : Closed K R U := by
    intro x hx y hy st
    refine (eu _).mpr ⟨x,hx,y,hy,?_,rfl⟩
    intro T ht ht'
    exact ht' x hx y hy (step_mono (sub ht ht') st)
  obtain ⟨A,ha,ea⟩ := relation_set h h.infinity hk (R := Step R U)
    (step_def h hr (Term.param hu) (first W 1) (first W 0).weaken)
  have au : A ⊆ U := by
    intro z hz
    obtain ⟨x,hx,y,hy,st,rfl⟩ := (ea _).mp hz
    exact cu x hx y hy st
  have ca : Closed K R A := fun x hx y hy st =>
    (ea _).mpr ⟨x,hx,y,hy,step_mono au st,rfl⟩
  refine ⟨U,hu,fun x hx y hy => ⟨?_,cu x hx y hy⟩⟩
  intro e
  obtain ⟨i,_,j,_,st,eq⟩ := (ea _).mp (sub ha ca e)
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
  exact st

end RankBound

open RankBound in
/-- An ordinal closed under bounds for internal countable partial functions
also bounds the ranks of internal well-founded relations on the naturals. -/
theorem rank_bound (h : TransitiveZF W) (hk : K ∈ W) (ho : K.IsOrdinal)
    (bound : ∀ f ∈ W, Functional f →
      ∃ a ∈ K, ∀ n : ℕ, ∀ y ∈ K, ZFSet.pair (nat n) y ∈ f → y ∈ a)
    (hr : R ∈ W) (wf : WellFounded (fun i j : ℕ => ZFSet.pair (nat i) (nat j) ∈ R)) :
    ∃ f : ℕ → V, omegaGraph f ∈ W ∧ (∀ i, f i ∈ K) ∧
      ∀ i j, ZFSet.pair (nat i) (nat j) ∈ R → f i ∈ f j := by
  obtain ⟨U,hu,eu⟩ := fixed h hk hr
  let Q (x y : V) := ZFSet.pair x y ∈ U ∧ ∀ z ∈ y, ZFSet.pair x z ∉ U
  have d : Definable W (fun v : Env 2 => Q (v 0) (v 1)) := by
    have x := first W 1
    have y := (first W 0).weaken
    apply ((Term.param hu).relation x y h).and
    apply Tower.ball h y
    exact ((Term.param hu).relation x.weaken (first W 2) h).neg
  obtain ⟨F,hf,ef⟩ := relation_set h h.infinity hk (R := Q) d
  have spec {x y : V} (he : ZFSet.pair x y ∈ F) : y ∈ K ∧ Q x y := by
    obtain ⟨a,_,b,hb,q,e⟩ := (ef _).mp he
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact ⟨hb,q⟩
  have fn : Functional F := by
    intro x y z ey ez
    obtain ⟨hy,qy⟩ := spec ey
    obtain ⟨hz,qz⟩ := spec ez
    rcases (ho.mem hy).mem_trichotomous (ho.mem hz) with lt|eq|gt
    · exact (qz.2 _ lt qy.1).elim
    · exact eq
    · exact (qy.2 _ gt qz.1).elim
  have least (i : ℕ) (y : V) (hy : y ∈ K) (e : ZFSet.pair (nat i) y ∈ U) :
      ∃ z, ZFSet.pair (nat i) z ∈ F := by
    induction y using ZFSet.inductionOn with
    | h y ih =>
      by_cases hx : ∃ z ∈ y, ZFSet.pair (nat i) z ∈ U
      · obtain ⟨z,hz,ez⟩ := hx
        exact ih z hz (ho.mem_trans hz hy) ez
      · exact ⟨y,(ef _).mpr ⟨_,nat_mem_omega i,y,hy,⟨e,fun z hz ez => hx ⟨z,hz,ez⟩⟩,rfl⟩⟩
  obtain ⟨b,hb,eb⟩ := bound F hf fn
  have total (i : ℕ) : ∃ z, ZFSet.pair (nat i) z ∈ F := by
    induction i using wf.induction with
    | h i ih =>
      apply least i b hb
      apply (eu _ (nat_mem_omega i) b hb).mpr
      intro x hx he
      obtain ⟨j,rfl⟩ := mem_omega.mp hx
      obtain ⟨z,hz⟩ := ih j he
      exact ⟨z,eb j z (spec hz).1 hz,(spec hz).2.1⟩
  choose f ef' using total
  have graph : omegaGraph f = F := by
    apply ZFSet.ext
    intro z
    rw [mem_omegaGraph]
    constructor
    · rintro ⟨i,rfl⟩
      exact ef' i
    · intro hz
      obtain ⟨x,hx,y,_,_,rfl⟩ := (ef _).mp hz
      obtain ⟨i,rfl⟩ := mem_omega.mp hx
      exact ⟨i,congrArg (ZFSet.pair (nat i)) (fn (ef' i) hz)⟩
  refine ⟨f,graph.symm ▸ hf,fun i => (spec (ef' i)).1,?_⟩
  intro i j edge
  obtain ⟨hi,qi⟩ := spec (ef' i)
  obtain ⟨hj,qj⟩ := spec (ef' j)
  obtain ⟨a,ha,ea⟩ := (eu _ (nat_mem_omega _) _ hj).mp qj.1 _ (nat_mem_omega i) edge
  rcases (ho.mem hi).mem_trichotomous (ho.mem hj) with lt|eq|gt
  · exact lt
  · exact (qi.2 a (eq.symm ▸ ha) ea).elim
  · exact (qi.2 a ((ho.mem hi).mem_trans ha gt) ea).elim

namespace Collapse

variable {M D : Set V} {G : Set (P K)}

/-- The rank graph belongs to the extension, with its values below the
ground height. No external countability hypothesis is required. -/
theorem rank_bound (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (hr : R ∈ (site h e.height).ext G)
    (wf : WellFounded (fun i j : ℕ => ZFSet.pair (nat i) (nat j) ∈ R)) :
    ∃ f : ℕ → V, omegaGraph f ∈ (site h e.height).ext G ∧ (∀ i, f i ∈ K) ∧
      ∀ i j, ZFSet.pair (nat i) (nat j) ∈ R → f i ∈ f j :=
  Universe.rank_bound ((site h e.height).generic_extension h hg)
    ((site h e.height).includes h hg.1 e.height) e.ordinal
    (fun _ hm hf => bounded_of_reflected e h hg
      (fun _ hw ht => reflect_dense e h hc hw ht hg) hm hf) hr wf

end Collapse

end Idempotent_Ultrafilters.Universe
