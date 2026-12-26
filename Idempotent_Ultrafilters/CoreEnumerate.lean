module

public import Idempotent_Ultrafilters.CutNames
public import Idempotent_Ultrafilters.RawValuation
public import Idempotent_Ultrafilters.InternalGeneric
public import Idempotent_Ultrafilters.CutSmall

/-! # Generic filters over smaller forcing extensions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

variable {P Q : Type} [Preorder P] [Preorder Q] {D : Set V} {K : V}

theorem SmallSet.image (h : TransitiveZF N) {A B : V} (ha : A ∈ N)
    (hb : B ∈ N) (hs : SmallSet N A) {f : V → V}
    (hg : ZFSet.range (fun z : {x : V // x ∈ A} => ZFSet.pair z.val (f z.val)) ∈ N)
    (he : ∀ b ∈ B, ∃ a ∈ A, f a = b) : SmallSet N B := by
  obtain ⟨u,hu,hf,ho⟩ := hs
  let R (i b : V) := ∃ a ∈ A, ZFSet.pair i a ∈ u ∧
    ZFSet.pair a b ∈ ZFSet.range (fun z : {x : V // x ∈ A} => ZFSet.pair z.val (f z.val))
  have hd : Definable N (fun v : Env 2 => R (v 0) (v 1)) := by
    unfold R
    apply Tower.bex h (Term.param ha)
    have z := first N 2
    exact ((Term.param hu).relation (first N 1).weaken z h).and
      ((Term.param hg).relation z (first N 0).weaken.weaken h)
  have aux {i b : V} (he : R i b) : f (applyGraph u i) = b := by
    obtain ⟨a,_,ei,eb⟩ := he
    obtain ⟨⟨t,_⟩,eq⟩ := ZFSet.mem_range.mp eb
    obtain ⟨e,et⟩ := ZFSet.pair_inj.mp eq
    rw [hf.apply_eq ei,← e]
    exact et
  obtain ⟨g,hm,eg⟩ := relation_set h h.infinity hb hd
  refine ⟨g,hm,?_,?_⟩
  · intro i a b ea eb
    obtain ⟨j,_,c,_,ex,eq⟩ := (eg _).mp ea
    obtain ⟨k,_,d,_,ey,eq'⟩ := (eg _).mp eb
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq'
    exact (aux ex).symm.trans (aux ey)
  · intro b hx
    obtain ⟨a,ha',rfl⟩ := he _ hx
    obtain ⟨n,en⟩ := ho _ ha'
    exact ⟨n,(eg _).mpr ⟨_,nat_mem_omega _,_,hx,
      ⟨_,ha',en,ZFSet.mem_range.mpr ⟨⟨_,ha'⟩,rfl⟩⟩,rfl⟩⟩

namespace Site

variable (S : Site M P) {G : Set P}

theorem small_core_value (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hg : S.GroundGeneric G) (hn : TransitiveZF N) (sub : S.ext G ⊆ N)
    (hs : ∀ X ∈ D, SmallSet N X) {A : V} (ha : S.CoreValue D G A) : SmallSet N A := by
  obtain ⟨X,hx,he⟩ := S.core_bound e ha
  have hm := e.part hx
  have hm' : A ∈ S.ext G := by
    obtain ⟨x,hy,rfl⟩ := ha
    exact (S.mem_ext G _).mpr ⟨x,e.part hy,rfl⟩
  exact SmallSet.image hn (sub (S.includes h hg.1 hm)) (sub hm') (hs _ hx)
    (sub (S.valuation h hg.1 hm)) he

theorem generic_over_stage (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : S.carrier ∈ D) (hg : S.GroundGeneric G) (hn : TransitiveZF N) (sub : S.ext G ⊆ N)
    (hs : ∀ X ∈ D, SmallSet N X) (hd : DependentChoice N) (T : Site (S.ext G) Q)
    (hw : S.CoreValue D G T.carrier) (q : Q) :
    ∃ H, T.GroundGeneric H ∧ q ∈ H ∧ T.labels H ∈ N ∧ T.ext H ⊆ N := by
  have ht := S.generic_extension h hg
  obtain ⟨B,hb,he⟩ := ht.power _ T.inside
  have sm := S.small_core_value e h hg hn sub hs (S.core_power e h hc hg hw hb he)
  obtain ⟨H,hH,hq,hu⟩ := T.internal_generic ht hn sub hd hb he sm q
  exact ⟨H,hH,hq,hu,T.minimal ht hn sub hu⟩

end Site

end Idempotent_Ultrafilters.Universe
