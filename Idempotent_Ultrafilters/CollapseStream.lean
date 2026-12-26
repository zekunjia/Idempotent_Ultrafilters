module

public import Idempotent_Ultrafilters.CollapseStreamBase
public import Idempotent_Ultrafilters.RawMinimal

/-!
# Reading one-coordinate generic filters as streams

For a nonempty alphabet the filter meets the requirement to decide
every finite initial segment. Its union therefore specifies a sequence
whose graph belongs to the extension, and the sequence determines the
entire extension by separation and valuation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {X : V} {M N : Set V} {G : Set (P {X})}

private theorem cover_prefix (h : TransitiveZF M) (hk : ({X} : V) ∈ M)
    (hx : ∃ y, y ∈ X) (hg : (site h hk).GroundGeneric G) (n : ℕ) :
    ∃ p ∈ G, ∀ i < n, ∃ y ∈ X,
      ZFSet.pair (ZFSet.pair X (nat i)) y ∈ (decode {X} p).val := by
  have hx' := h.transitive hk (ZFSet.mem_singleton.mpr rfl)
  have test : Definable M (fun v : Env 1 => ∀ j ∈ nat n, ∃ y ∈ X,
      ZFSet.pair (ZFSet.pair X j) y ∈ v 0) := by
    apply Tower.ball h (Term.param (nat_mem_model h n))
    apply Tower.bex h (Term.param hx')
    exact (first M 0).weaken.weaken.relation
      ((Term.param hx').pair (first M 1).weaken h) (first M 2) h
  obtain ⟨D,hd,ed⟩ := test.separate h (site h hk).inside
  have den : Dense {p | (site h hk).code p ∈ D} := by
    intro p
    obtain ⟨f,hf,m,hm⟩ := exists_block_le hx p
    refine ⟨block X f hf (max m n), (ed _).mpr ⟨(site h hk).point _,?_⟩,
      ((block_le hf hf _ _).mpr ⟨le_max_left _ _,fun _ _ => rfl⟩).trans hm⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_nat_iff.mp hj
    exact ⟨f i,hf i,(mem_block hf _ i _).mpr ⟨hi.trans_le (le_max_right _ _),rfl⟩⟩
  obtain ⟨p,hp,ep⟩ := hg.2 D hd den
  exact ⟨p,hp,fun i hi => ((ed _).mp ep).2 _ (nat_mem.mpr hi)⟩

theorem stream_graph (h : TransitiveZF M) (hk : ({X} : V) ∈ M) {f : ℕ → V}
    (hf : ∀ i, f i ∈ X) (hg : (site h hk).GroundGeneric (stream X f)) :
    omegaGraph f ∈ (site h hk).ext (stream X f) := by
  let S := site h hk
  let H := stream X f
  have hx := S.includes h hg.1 (h.transitive hk (ZFSet.mem_singleton.mpr rfl))
  let U := ZFSet.sUnion (S.labels H)
  have test : ∀ i y, ZFSet.pair (ZFSet.pair X (nat i)) y ∈ U ↔ f i = y := by
    intro i y
    rw [show U = ZFSet.sUnion (S.labels H) from rfl,ZFSet.mem_sUnion]
    constructor
    · rintro ⟨q,hq,he⟩
      obtain ⟨⟨p,hp⟩,rfl⟩ := ZFSet.mem_range.mp hq
      exact (hp i y he).symm
    · rintro rfl
      exact ⟨_,ZFSet.mem_range.mpr ⟨⟨_,block_mem_stream hf (i+1)⟩,rfl⟩,
        (mem_block hf (i+1) i _).mpr ⟨Nat.lt_succ_self _,rfl⟩⟩
  have fit : ∀ N : Set V, TransitiveZF N → X ∈ N → U ∈ N → omegaGraph f ∈ N := by
    intro N hn hX hu
    obtain ⟨R,hr,er⟩ := relation_set hn hn.infinity hX
      (R := fun i y => ZFSet.pair (ZFSet.pair X i) y ∈ U)
      ((Term.param hu).relation ((Term.param hX).pair (first N 1) hn) (first N 0).weaken hn)
    have eq : R = omegaGraph f := by
      ext z
      rw [er,mem_omegaGraph]
      constructor
      · rintro ⟨j,hj,y,_,e,rfl⟩
        obtain ⟨i,rfl⟩ := mem_omega.mp hj
        exact ⟨i,ZFSet.pair_inj.mpr ⟨rfl,(test i y).mp e⟩⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,nat_mem_omega i,_,hf i,(test i _).mpr rfl,rfl⟩
    exact eq ▸ hr
  exact fit _ (S.generic_extension h hg) hx
    ((S.generic_extension h hg).unions _ (S.generic_mem h hg.1))

theorem read_stream (h : TransitiveZF M) (hk : ({X} : V) ∈ M)
    (hx : ∃ y, y ∈ X) (hg : (site h hk).GroundGeneric G) :
    ∃ f : ℕ → V, (∀ i, f i ∈ X) ∧ G = stream X f ∧ omegaGraph f ∈ (site h hk).ext G := by
  have ex (i : ℕ) : ∃ y ∈ X, ∃ p ∈ G,
      ZFSet.pair (ZFSet.pair X (nat i)) y ∈ (decode {X} p).val := by
    obtain ⟨p,hp,e⟩ := cover_prefix h hk hx hg (i+1)
    obtain ⟨y,hy,ey⟩ := e i (Nat.lt_succ_self i)
    exact ⟨y,hy,p,hp,ey⟩
  choose f hf vf using ex
  have sub : G ⊆ stream X f := by
    intro p hp i y he
    obtain ⟨q,hq,eq⟩ := vf i
    obtain ⟨r,_,rp,rq⟩ := hg.1.common hp hq
    exact (decode {X} r).graph (rp he) (rq eq)
  have eq : G = stream X f := by
    apply Set.Subset.antisymm sub
    intro p hp
    obtain ⟨n,hn⟩ := stream_bound hf hp
    obtain ⟨q,hq,cover⟩ := cover_prefix h hk hx hg n
    have le : q ≤ block X f hf n := by
      apply (le_block hf n).mpr
      intro i hi
      obtain ⟨y,_,ey⟩ := cover i hi
      rwa [← sub hq i y ey]
    exact hg.1.upward hq (le.trans hn)
  refine ⟨f,hf,eq,?_⟩
  rw [eq] at hg ⊢
  exact stream_graph h hk hf hg

theorem stream_labels (h : TransitiveZF M) (hk : ({X} : V) ∈ M)
    (hN : TransitiveZF N) (sub : M ⊆ N) {f : ℕ → V} (hf : omegaGraph f ∈ N) :
    (site h hk).labels (stream X f) ∈ N := by
  let S := site h hk
  have hx := sub (h.transitive hk (ZFSet.mem_singleton.mpr rfl))
  have test : Definable N (fun v : Env 1 => ∀ j ∈ ZFSet.omega, ∀ y ∈ X,
      ZFSet.pair (ZFSet.pair X j) y ∈ v 0 → ZFSet.pair j y ∈ omegaGraph f) := by
    apply Tower.ball hN (Term.param hN.infinity)
    apply Tower.ball hN (Term.param hx)
    have j := (first N 1).weaken
    have y := first N 2
    exact ((first N 0).weaken.weaken.relation ((Term.param hx).pair j hN) y hN).imp
      ((Term.param hf).relation j y hN)
  obtain ⟨A,ha,ea⟩ := test.separate hN (sub S.inside)
  have eq : A = S.labels (stream X f) := by
    ext z
    rw [ea,Site.labels,ZFSet.mem_range]
    constructor
    · rintro ⟨hz,e⟩
      obtain ⟨p,rfl⟩ := (S.elements _).mp hz
      refine ⟨⟨p,?_⟩,rfl⟩
      intro i y hy
      obtain ⟨j,b,hb,ej⟩ := single_row hy
      have eqy : b = y := (ZFSet.pair_inj.mp ej).2
      exact (pair_mem_omegaGraph.mp (e _ (nat_mem_omega i) y (eqy ▸ hb) hy)).symm
    · rintro ⟨⟨p,hp⟩,rfl⟩
      refine ⟨S.point p,?_⟩
      intro j hj y _ e
      obtain ⟨i,rfl⟩ := mem_omega.mp hj
      exact pair_mem_omegaGraph.mpr (hp i y e).symm
  exact eq ▸ ha

theorem stream_ext (h : TransitiveZF M) (hk : ({X} : V) ∈ M)
    (hN : TransitiveZF N) (sub : M ⊆ N) {f : ℕ → V} (hf : omegaGraph f ∈ N) :
    (site h hk).ext (stream X f) ⊆ N :=
  (site h hk).minimal h hN sub (stream_labels h hk hN sub hf)

end Idempotent_Ultrafilters.Universe.Collapse
