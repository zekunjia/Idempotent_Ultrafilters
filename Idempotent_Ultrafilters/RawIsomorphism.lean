module

public import Idempotent_Ultrafilters.RawGeneric
public import Idempotent_Ultrafilters.RawMinimal
public import Idempotent_Ultrafilters.RawGather

/-!
# Transport between distinct ground-coded forcing orders

The isomorphism acts on external condition types. Its graph on codes
is definable in the ground, so dense tests pull back to ground tests.
Each extension can reconstruct the other's generic labels using that
graph, and minimality gives equality of the two extensions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P Q : Type} [Preorder P] [Preorder Q]
  (S : Site M P) (T : Site M Q) {G : Set P}

abbrev GroundIso (e : P ≃o Q) : Prop :=
  ∀ {k : ℕ} {x y : Env k → V}, Term M x → Term M y →
    Definable M (fun v => ∃ p : P, S.code p = x v ∧ T.code (e p) = y v)

theorem map_inverse (e : P ≃o Q) (he : S.GroundIso T e) : T.GroundIso S e.symm := by
  intro k x y hx hy
  apply (he hy hx).congr
  intro v _
  constructor
  · rintro ⟨p,hp,hq⟩
    exact ⟨e p,hq,by rwa [e.symm_apply_apply]⟩
  · rintro ⟨q,hq,hp⟩
    exact ⟨e.symm q,hp,by rwa [e.apply_symm_apply]⟩

theorem map_graph (h : TransitiveZF M) (e : P ≃o Q) (he : S.GroundIso T e) :
    ∃ R ∈ M, ∀ x y, ZFSet.pair x y ∈ R ↔ ∃ p : P, S.code p = x ∧ T.code (e p) = y := by
  obtain ⟨R,hr,hd⟩ := relation_set h S.inside T.inside
    (R := fun x y => ∃ p : P, S.code p = x ∧ T.code (e p) = y)
    (he (first M 1) (first M 0).weaken)
  refine ⟨R,hr,fun x y => (hd _).trans ?_⟩
  constructor
  · rintro ⟨_,_,_,_,hv,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact hv
  · rintro ⟨p,rfl,rfl⟩
    exact ⟨_,S.point p,_,T.point (e p),⟨p,rfl,rfl⟩,rfl⟩

theorem map_generic (h : TransitiveZF M) (e : P ≃o Q) (he : S.GroundIso T e)
    (hg : S.GroundGeneric G) : T.GroundGeneric (e '' G) := by
  refine ⟨⟨hg.1.inhabited.image e,?_,?_⟩,?_⟩
  · rintro _ q ⟨p,hp,rfl⟩ hpq
    have hle : p ≤ e.symm q := by simpa using e.symm.monotone hpq
    exact ⟨_,hg.1.upward hp hle,e.apply_symm_apply q⟩
  · rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,rp,rq⟩ := hg.1.common hp hq
    exact ⟨_,Set.mem_image_of_mem e hr,e.monotone rp,e.monotone rq⟩
  · intro B hb hd
    have test : Definable M (fun v : Env 1 =>
        ∃ y ∈ B, ∃ p : P, S.code p = v 0 ∧ T.code (e p) = y) := by
      apply Tower.bex h (Term.param hb)
      exact he (first M 0).weaken (first M 1)
    obtain ⟨D,hD,hiff⟩ := test.separate h S.inside
    have law (p : P) : S.code p ∈ D ↔ T.code (e p) ∈ B := by
      rw [hiff,and_iff_right (S.point p)]
      constructor
      · rintro ⟨_,hy,q,eq,rfl⟩
        rwa [← S.inj eq]
      · exact fun hy => ⟨_,hy,p,rfl,rfl⟩
    have dense : Dense {p | S.code p ∈ D} := by
      intro p
      obtain ⟨q,hq,hqp⟩ := hd (e p)
      exact ⟨e.symm q,(law _).mpr (by rwa [e.apply_symm_apply]),by simpa using e.symm.monotone hqp⟩
    obtain ⟨p,hp,hp'⟩ := hg.2 D hD dense
    exact ⟨_,Set.mem_image_of_mem e hp,(law p).mp hp'⟩

theorem map_labels (h : TransitiveZF M) (e : P ≃o Q) (he : S.GroundIso T e)
    (hg : S.GroundGeneric G) : T.labels (e '' G) ∈ S.ext G := by
  have hn := S.generic_extension h hg
  have sub := S.includes h hg.1
  obtain ⟨R,hr,heq⟩ := S.map_graph T h e he
  have hl : S.labels G ∈ S.ext G := S.generic_mem h hg.1
  have test : Definable (S.ext G) (fun v : Env 1 => ∃ x ∈ S.labels G, ZFSet.pair x (v 0) ∈ R) := by
    apply Tower.bex hn (Term.param hl)
    exact (Term.param (sub hr)).relation (first _ 1) (first _ 0).weaken hn
  obtain ⟨Y,hy,hiff⟩ := test.separate hn (sub T.inside)
  have eq : Y = T.labels (e '' G) := by
    apply ZFSet.ext
    intro y
    rw [hiff,labels,labels,ZFSet.mem_range]
    constructor
    · rintro ⟨_,x,hx,hm⟩
      obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hx
      obtain ⟨q,eq,rfl⟩ := (heq _ _).mp hm
      have hq : q ∈ G := (S.inj eq).symm ▸ p.property
      exact ⟨⟨_,Set.mem_image_of_mem e hq⟩,rfl⟩
    · rintro ⟨⟨_,p,hp,rfl⟩,rfl⟩
      exact ⟨T.point _,S.code p,ZFSet.mem_range.mpr ⟨⟨p,hp⟩,rfl⟩,(heq _ _).mpr ⟨p,rfl,rfl⟩⟩
  rwa [← eq]

theorem map_sub (h : TransitiveZF M) (e : P ≃o Q) (he : S.GroundIso T e)
    (hg : S.GroundGeneric G) : T.ext (e '' G) ⊆ S.ext G :=
  T.minimal h (S.generic_extension h hg) (S.includes h hg.1) (S.map_labels T h e he hg)

theorem map_ext (h : TransitiveZF M) (e : P ≃o Q) (he : S.GroundIso T e)
    (hg : S.GroundGeneric G) : T.ext (e '' G) = S.ext G := by
  refine Set.Subset.antisymm (S.map_sub T h e he hg) ?_
  have hsub := T.map_sub S h e.symm (S.map_inverse T e he) (S.map_generic T h e he hg)
  have eq : e.symm '' (e '' G) = G := by
    rw [Set.image_image]
    simp
  rwa [eq] at hsub

end Idempotent_Ultrafilters.Universe.Site
