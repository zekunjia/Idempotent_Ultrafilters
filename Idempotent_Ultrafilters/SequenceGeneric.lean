module

public import Idempotent_Ultrafilters.SequenceUnion
public import Idempotent_Ultrafilters.RawQuotientHit

/-! # Coverage by an unrestricted generic sequence -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SequenceSite

open ForcingName

variable {M : Set V} {A a : V} {G : Set (P M A)}

/-- Every value, including any value already used, may be appended at
the next index of any condition. -/
theorem append (h : TransitiveZF M) (ma : A ∈ M) (p : P M A) (ea : a ∈ A) :
    ∃ q ≤ p, q.length = insert p.length p.length ∧
      q.graph = insert (ZFSet.pair p.length a) p.graph := by
  obtain ⟨md,mf,v,_⟩ := p.spec h ma
  have old {x y : V} (e : ZFSet.pair x y ∈ p.graph) : x ∈ p.length :=
    (ZFSet.pair_mem_prod.mp (v.sub e)).1
  have fresh (y) : ZFSet.pair p.length y ∉ p.graph :=
    fun e => ZFSet.mem_irrefl _ (old e)
  have valid : Valid M A (insert p.length p.length)
      (insert (ZFSet.pair p.length a) p.graph) := by
    refine ⟨ZFSet.isOrdinal_succ v.ord,v.small.insert h md,?_,?_,?_⟩
    · intro i x y hx hy
      simp only [ZFSet.mem_insert_iff,ZFSet.pair_inj] at hx hy
      rcases hx with ⟨rfl,rfl⟩ | hx
      · rcases hy with ⟨_,e⟩ | hy
        · exact e.symm
        · exact (fresh _ hy).elim
      · rcases hy with ⟨rfl,rfl⟩ | hy
        · exact (fresh _ hx).elim
        · exact v.func hx hy
    · intro z hz
      rcases ZFSet.mem_insert_iff.mp hz with rfl|old
      · exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert _ _,ea⟩
      · obtain ⟨i,hi,x,hx,rfl⟩ := ZFSet.mem_prod.mp (v.sub old)
        exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_insert_of_mem _ hi,hx⟩
    · intro i hi
      rcases ZFSet.mem_insert_iff.mp hi with rfl|old
      · exact ⟨a,ea,ZFSet.mem_insert _ _⟩
      · obtain ⟨x,hx,hit⟩ := v.total i old
        exact ⟨x,hx,ZFSet.mem_insert_of_mem _ hit⟩
  obtain ⟨q,eq,eg⟩ := P.realize h ma (insert_mem h md md)
    (insert_mem h (ordered_mem h md (h.transitive ma ea)) mf) valid
  refine ⟨q,?_,eq,eg⟩
  rw [P.le_iff,eg]
  exact fun _ e => ZFSet.mem_insert_of_mem _ e

theorem coverage (h : TransitiveZF M) (ma : A ∈ M) (hg : (site h ma).GroundGeneric G)
    (ea : a ∈ A) : ∃ p ∈ G, ∃ i ∈ p.length, ZFSet.pair i a ∈ p.graph := by
  let F (p : V) := ∃ i ∈ leftPart p, ZFSet.pair i a ∈ rightPart p
  have test : Definable M (fun v : Env 1 => F (v 0)) := by
    unfold F
    apply Tower.bex h ((first M 0).leftPart h)
    exact ((first M 0).rightPart h).weaken.relation (first M 1)
      (Term.param (h.transitive ma ea)) h
  apply (site h ma).hit_of_refinable h hg test
  intro p _
  obtain ⟨q,le,eq,eg⟩ := append h ma p ea
  refine ⟨q,le,?_⟩
  change ∃ i ∈ q.length, ZFSet.pair i a ∈ q.graph
  rw [eq,eg]
  exact ⟨p.length,ZFSet.mem_insert _ _,ZFSet.mem_insert _ _⟩

noncomputable def indices (G : Set (P M A)) := lengthOf (Subtype.val : G → P M A)

noncomputable def graph (G : Set (P M A)) := graphOf (Subtype.val : G → P M A)

private theorem union_mem (h : TransitiveZF M) (ma : A ∈ M) (hg : (site h ma).GroundGeneric G)
    {F : V → V} (defn : Endomap ((site h ma).ext G) F) :
    ZFSet.sUnion (ZFSet.range fun p : G => F p.val.code) ∈ (site h ma).ext G := by
  let S := site h ma
  have hn := S.generic_extension h hg
  obtain ⟨T,mt,et⟩ := (defn (first _ 0)).image hn (S.generic_mem h hg.1)
  have eq : T = ZFSet.range (fun p : G => F p.val.code) := by
    ext z
    rw [et,ZFSet.mem_range]
    constructor
    · rintro ⟨p,mp,rfl⟩
      obtain ⟨q,rfl⟩ := ZFSet.mem_range.mp mp
      exact ⟨q,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨_,ZFSet.mem_range.mpr ⟨p,rfl⟩,rfl⟩
  rw [← eq]
  exact hn.unions _ mt

theorem indices_mem (h : TransitiveZF M) (ma : A ∈ M) (hg : (site h ma).GroundGeneric G) :
    indices G ∈ (site h ma).ext G :=
  union_mem h ma hg (F := leftPart) (fun t => t.leftPart ((site h ma).generic_extension h hg))

theorem graph_mem (h : TransitiveZF M) (ma : A ∈ M) (hg : (site h ma).GroundGeneric G) :
    graph G ∈ (site h ma).ext G :=
  union_mem h ma hg (F := rightPart) (fun t => t.rightPart ((site h ma).generic_extension h hg))

theorem functional (h : TransitiveZF M) (ma : A ∈ M) (hg : (site h ma).GroundGeneric G) :
    Functional (graph G) := by
  apply graph_func h ma
  intro p q
  obtain ⟨r,er,rp,rq⟩ := hg.1.common p.property q.property
  exact ⟨⟨r,er⟩,rp,rq⟩

theorem onto (h : TransitiveZF M) (ma : A ∈ M) (hg : (site h ma).GroundGeneric G) :
    ∀ a ∈ A, ∃ i ∈ indices G, ZFSet.pair i a ∈ graph G := by
  intro x ex
  obtain ⟨p,ep,i,ei,hit⟩ := coverage h ma hg ex
  exact ⟨i,mem_length.mpr ⟨⟨p,ep⟩,ei⟩,mem_graph.mpr ⟨⟨p,ep⟩,hit⟩⟩

end Idempotent_Ultrafilters.Universe.SequenceSite
