module

public import Idempotent_Ultrafilters.InnerCover
public import Idempotent_Ultrafilters.RawPair
public import Idempotent_Ultrafilters.RawUniform
public import Idempotent_Ultrafilters.UniverseBoundaries

/-! # Minimality over the reals and downward transfer for reservoir generics -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N : Set V}

/-- A transitive inner model containing all the reals and all the ordinals.
Minimality ranges over all such submodels, not just definable classes. -/
structure RealModel (W N : Set V) : Prop where
  zf : TransitiveZF N
  sub : N ⊆ W
  same : reals N = reals W
  ord : ∀ x : V, x.IsOrdinal → (x ∈ N ↔ x ∈ W)

structure LeastRealModel (W N : Set V) : Prop extends RealModel W N where
  least : ∀ A, RealModel W A → N ⊆ A

variable {W : Set V}

theorem RealModel.inner (h : TransitiveZF W) : RealModel W (realInner W) :=
  ⟨realInner.zf h,realInner.subset _,realInner.same_reals h,
    fun _ ho => realInner.same_ordinals h ho⟩

theorem RealModel.trans (a : RealModel W M) (b : RealModel M N) : RealModel W N :=
  ⟨b.zf,b.sub.trans a.sub,b.same.trans a.same,
    fun x ho => (b.ord x ho).trans (a.ord x ho)⟩

namespace LeastRealModel

theorem unique (a : LeastRealModel W M) (b : LeastRealModel W N) : M = N :=
  Set.Subset.antisymm (a.least _ b.toRealModel) (b.least _ a.toRealModel)

theorem fixed (n : LeastRealModel W N) : realInner N = N :=
  Set.Subset.antisymm (realInner.subset _) (n.least _ (n.trans (RealModel.inner n.zf)))

theorem cover (n : LeastRealModel W N) : Cover N :=
  n.fixed ▸ realInner.cover n.zf

theorem dependent (n : LeastRealModel W N) (h : TransitiveZF W) (hc : DependentChoice W) :
    DependentChoice N :=
  n.cover.descend_dc n.zf h n.sub n.same hc

end LeastRealModel

/-- The two initial models need not agree on their families of reals.
We first restrict one generic from the larger model, then use invariance
to remove the restriction that the smaller generic extend to it. -/
theorem descend_exclusion (hm : TransitiveZF M) (hn : TransitiveZF N)
    (cm : DependentChoice M) (cn : DependentChoice N) (sub : M ⊆ N) (eq : reals M = reals N)
    {G : Set (Reservoir N)} (hg : Generic G)
    (no : ¬ HasIdempotent ((reservoirSite hn).ext G))
    {F : Set (Reservoir M)} (hf : Generic F) :
    ¬ HasIdempotent ((reservoirSite hm).ext F) := by
  obtain ⟨H,hh,_,inc⟩ := nested hm hn sub eq hg
  have re := (hh.adjoins hm cm).same.symm.trans (eq.trans (hg.adjoins hn cn).same)
  intro bad
  obtain ⟨U,mu,free,idem⟩ := (generic_invariance hm cm hf hh).mp bad
  exact no ⟨U,inc mu,re ▸ free,re ▸ idem⟩

end Idempotent_Ultrafilters.Universe
