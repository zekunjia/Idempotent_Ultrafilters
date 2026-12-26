module

public import Idempotent_Ultrafilters.OrderCountBase
public import Idempotent_Ultrafilters.OrderClosure

/-! # Well-orders with countable initial segments -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

def ShortOrder (M : Set V) (A L : V) : Prop :=
  IndexOrder M A L ∧ ∀ y ∈ A, ∃ f ∈ M, Functional f ∧
    ∀ x ∈ A, ZFSet.pair x y ∈ L → ∃ n : ℕ, ZFSet.pair (nat n) x ∈ f

def ShortReals (M : Set V) := ∃ L ∈ M, ShortOrder M (family (reals M)) L

theorem ShortReals.orders (hs : ShortReals M) : OrdersReals M := by
  obtain ⟨L,hl,ho⟩ := hs
  exact ⟨L,hl,ho.1⟩

namespace OrderSite

variable {A D : V}

theorem union_short (h : TransitiveZF M) (ha : A ∈ M) (hd : D ∈ M)
    (hv : ∀ L ∈ D, Short M A L)
    (hdir : ∀ L ∈ D, ∀ K ∈ D, ∃ T ∈ D, Ends T L ∧ Ends T K)
    (hh : ∀ y ∈ A, ∃ L ∈ D, ZFSet.pair y y ∈ L) :
    ShortOrder M A (ZFSet.sUnion D) := by
  obtain ⟨⟨B,_,hb,ho,he⟩,hends⟩ :=
    valid_union h ha hd (fun L hl => (hv L hl).valid) hdir
  have eq : A = B := by
    apply ZFSet.ext
    intro x
    refine ⟨fun hx => ?_,fun hx => hb hx⟩
    obtain ⟨L,hl,hh'⟩ := hh x hx
    obtain ⟨z,hz,_,_,e⟩ := he _ (ZFSet.mem_sUnion.mpr ⟨L,hl,hh'⟩)
    exact (ZFSet.pair_inj.mp e).1.symm ▸ hz
  subst B
  refine ⟨ho,?_⟩
  intro y hy
  obtain ⟨L,hl,hyy⟩ := hh y hy
  obtain ⟨C,_,_,_,hpair,f,hf,hfun,hs⟩ := hv L hl
  refine ⟨f,hf,hfun,fun x _ hxy => ?_⟩
  obtain ⟨z,hz,_,_,e⟩ := hpair _ ((hends L hl).2 x y hyy hxy)
  exact hs x ((ZFSet.pair_inj.mp e).1.symm ▸ hz)

theorem Short.upward {L : V} (hv : Short M A L) (h : TransitiveZF M)
    (hl : L ∈ M) (hs : M ⊆ N) : Short N A L := by
  obtain ⟨B,hb,hsub,ho,he,f,hf,hg,hc⟩ := hv
  exact ⟨B,hs hb,hsub,ho.upward h hb hl,he,f,hs hf,hg,hc⟩

theorem short_generic (h : TransitiveZF M) (ha : A ∈ M)
    (S : Site M (Q M A)) (eq : ∀ p, S.code p = p.val.val)
    {G : Set (Q M A)} (hg : S.GroundGeneric G)
    (hh : ∀ x ∈ A, ∃ p ∈ G, ZFSet.pair x x ∈ p.val.val) :
    ∃ L ∈ S.ext G, ShortOrder (S.ext G) A L := by
  have hn := S.generic_extension h hg
  have inc := S.includes h hg.1
  have hd : S.labels G ∈ S.ext G := S.generic_mem h hg.1
  have mem (L : V) : L ∈ S.labels G ↔ ∃ p ∈ G, p.val.val = L := by
    rw [Site.labels,ZFSet.mem_range]
    simp only [eq,Subtype.exists,exists_prop]
  refine ⟨_,hn.unions _ hd,union_short hn (inc ha) hd ?_ ?_ ?_⟩
  · intro L hl
    obtain ⟨p,_,rfl⟩ := (mem L).mp hl
    exact p.property.upward h p.val.mem inc
  · intro L hl K hk
    obtain ⟨p,hp,rfl⟩ := (mem L).mp hl
    obtain ⟨q,hq,rfl⟩ := (mem K).mp hk
    obtain ⟨r,hr,e,f⟩ := hg.1.common hp hq
    exact ⟨_,(mem _).mpr ⟨r,hr,rfl⟩,e,f⟩
  · intro x hx
    obtain ⟨p,hp,he⟩ := hh x hx
    exact ⟨_,(mem _).mpr ⟨p,hp,rfl⟩,he⟩

end OrderSite

end Idempotent_Ultrafilters.Universe
