module

public import Idempotent_Ultrafilters.CollapseAvoid
public import Idempotent_Ultrafilters.CollapseEnumerates
public import Idempotent_Ultrafilters.SmallOrdinal
public import Idempotent_Ultrafilters.RamseyCriterion

/-! # A full collapse and its ordinal-real inner model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

def FirstUncountable (M : Set V) (K : V) :=
  K ∈ M ∧ K.IsOrdinal ∧ ¬ SmallSet M K ∧ ∀ a ∈ K, SmallSet M a

/-- Only the candidate ordinal must be in the smaller model. No assumptions
of choice or agreement on higher ordinals are needed. -/
theorem first_uncountable_iff (h : TransitiveZF M) (hn : TransitiveZF N)
    (sub : M ⊆ N) (same : reals M = reals N) {K : V} (hk : K ∈ M) :
    FirstUncountable M K ↔ FirstUncountable N K := by
  simp only [FirstUncountable, hk, sub hk, true_and]
  apply and_congr_right
  intro ho
  refine and_congr (not_congr (small_ordinal_iff h hn sub same hk ho)) ?_
  exact forall_congr' fun _ => forall_congr' fun ha =>
    small_ordinal_iff h hn sub same (h.transitive hk ha) (ho.mem ha)

theorem FirstUncountable.inner (h : TransitiveZF M) {K : V}
    (he : FirstUncountable M K) : FirstUncountable (realInner M) K :=
  (first_uncountable_iff (realInner.zf h) h (realInner.subset M) (realInner.same_reals h)
    ((realInner.same_ordinals h he.2.1).mpr he.1)).mpr he

namespace Collapse
variable {D : Set V} {K : V} {G : Set (P K)}

theorem first_uncountable (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    FirstUncountable ((site h e.height).ext G) K :=
  ⟨(site h e.height).includes h hg.1 e.height,e.ordinal,regular e h hc hg,
    fun _ ha => collapses h e.height hg ha⟩

/-- The lower model in this pair precedes the adjunction of any filter. -/
structure Models (M W : Set V) (K : V) : Prop where
  outer : TransitiveZF W
  choice : InternalChoice W
  ordinal_height : ∀ x : V, x.IsOrdinal → (x ∈ W ↔ x ∈ M)
  first : FirstUncountable W K
  lower : TransitiveZF (realInner W)
  dependent : DependentChoice (realInner W)
  cover : Cover (realInner W)
  reals_eq : reals (realInner W) = reals W
  ordinals_eq : ∀ x : V, x.IsOrdinal → (x ∈ realInner W ↔ x ∈ W)
  lower_first : FirstUncountable (realInner W) K
  no_free : ¬ HasFree (realInner W)
  no_order : ¬ OrdersReals (realInner W)

theorem models (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    Models M ((site h e.height).ext G) K := by
  let S := site h e.height
  have hw := S.generic_extension h hg
  have ch := S.full_choice h hg.1 hw hc
  have ho := first_uncountable e h hc hg
  have hn := no_inner_free e h hc hg
  have hi : ¬ HasIdempotent (realInner (S.ext G)) := by
    rintro ⟨U,hu,hf,_⟩
    exact hn ⟨U,hu,hf⟩
  exact ⟨hw,ch,S.ordinals h hg.1,ho,realInner.zf hw,
    realInner.dependent hw (ch.dependentChoice hw),realInner.cover hw,realInner.same_reals hw,
    fun _ => realInner.same_ordinals hw,ho.inner hw,hn,
    ((realInner.cover hw).no_order (realInner.zf hw) hi).2⟩

theorem build_models (e : InaccessibleCut M D K) (h : TransitiveZF M) (hm : M.Countable)
    (hc : InternalChoice M) : ∃ G, (site h e.height).GroundGeneric G ∧
      ((site h e.height).ext G).Countable ∧ Models M ((site h e.height).ext G) K := by
  obtain ⟨G,hg,_,hw,_⟩ := (site h e.height).generic_exists h hm ((decode K).symm (start K))
  exact ⟨G,hg,hw,models e h hc hg⟩

theorem Models.separation {W : Set V} (m : Models M W K) (hw : W.Countable)
    (hr : RamseyDomain (realInner W)) (hu : UniformDomain (realInner W))
    (hn : ¬ ∃ J, EndpointIdeal (realInner W) J) :
    ∃ G : Set (Reservoir (realInner W)), Generic G ∧
      let A := (reservoirSite m.lower).ext G
      A.Countable ∧ Adjoins (realInner W) A (genericFamily G) ∧
        ∃ B : Set V, B.Countable ∧ SeparationPair A B (genericFamily G) := by
  have hm := hw.mono (realInner.subset W)
  let p : Reservoir (realInner W) := ⟨Set.univ,univ_real m.lower,Set.infinite_univ⟩
  obtain ⟨G,hg,_,ha,had⟩ := adjoin m.lower hm m.dependent p
  exact ⟨G,hg,ha,had,ramsey_separation m.lower hm m.dependent hr hu m.cover hn hg⟩

end Collapse

end Idempotent_Ultrafilters.Universe
