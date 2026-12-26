module

public import Idempotent_Ultrafilters.RawGeneric
public import Idempotent_Ultrafilters.RawMinimal
public import Idempotent_Ultrafilters.RawGather

/-!
# Weak homogeneity of ground-coded forcing

An order automorphism whose graph is definable on condition codes moves
generic filters without changing the extension. To compare two assertions
over ground parameters, we move a witnessing condition for one of them
into compatibility with a witness for the other. A single generic below
both witnesses then reads both assertions in the same domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

/-- The automorphism is externally given, but its action on labels must
be expressible in the ground. -/
def GroundMap (e : P ≃o P) :=
  ∀ {k : ℕ} {x y : Env k → V}, Term M x → Term M y →
    Definable M (fun v => ∃ a : P, S.code a = x v ∧ S.code (e a) = y v)

def WeakHomogeneous :=
  ∀ p q : P, ∃ e : P ≃o P, (∃ r, r ≤ e p ∧ r ≤ q) ∧ S.GroundMap e

variable {G H : Set P} {e : P ≃o P}

theorem ground_inverse (he : S.GroundMap e) : S.GroundMap e.symm := by
  intro k x y hx hy
  apply (he hy hx).congr
  intro v _
  constructor
  · rintro ⟨p,hp,hq⟩
    exact ⟨e p,hq,by rwa [e.symm_apply_apply]⟩
  · rintro ⟨p,hp,hq⟩
    exact ⟨e.symm p,hq,by rwa [e.apply_symm_apply]⟩

theorem ground_map_graph (h : TransitiveZF M) (he : S.GroundMap e) :
    ∃ R ∈ M, ∀ x y, ZFSet.pair x y ∈ R ↔ ∃ a : P, S.code a = x ∧ S.code (e a) = y := by
  obtain ⟨R,hr,hd⟩ := relation_set h S.inside S.inside
    (R := fun x y => ∃ a : P, S.code a = x ∧ S.code (e a) = y)
    (he (first M 1) (first M 0).weaken)
  refine ⟨R,hr,fun x y => (hd _).trans ?_⟩
  constructor
  · rintro ⟨_,_,_,_,hv,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact hv
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨_,S.point a,_,S.point (e a),⟨a,rfl,rfl⟩,rfl⟩

theorem transport_generic (h : TransitiveZF M) (he : S.GroundMap e)
    (hg : S.GroundGeneric G) : S.GroundGeneric (e '' G) := by
  refine ⟨⟨hg.1.inhabited.image e,?_,?_⟩,?_⟩
  · rintro _ q ⟨p,hp,rfl⟩ hpq
    have hle : p ≤ e.symm q := by simpa using e.symm.monotone hpq
    exact ⟨_,hg.1.upward hp hle,e.apply_symm_apply q⟩
  · rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,rp,rq⟩ := hg.1.common hp hq
    exact ⟨_,Set.mem_image_of_mem e hr,e.monotone rp,e.monotone rq⟩
  · intro B hb hd
    have test : Definable M (fun v : Env 1 =>
        ∃ y ∈ B, ∃ p : P, S.code p = v 0 ∧ S.code (e p) = y) := by
      apply Tower.bex h (Term.param hb)
      exact he (first M 0).weaken (first M 1)
    obtain ⟨D,hD,hiff⟩ := test.separate h S.inside
    have law (p : P) : S.code p ∈ D ↔ S.code (e p) ∈ B := by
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

/-- The image of the labels is obtained inside the original extension by
separation with the ground graph. -/
theorem transport_labels (h : TransitiveZF M) (he : S.GroundMap e)
    (hg : S.GroundGeneric G) : S.labels (e '' G) ∈ S.ext G := by
  have hn := S.generic_extension h hg
  have sub := S.includes h hg.1
  obtain ⟨R,hr,heq⟩ := S.ground_map_graph h he
  have hl : S.labels G ∈ S.ext G := S.generic_mem h hg.1
  have test : Definable (S.ext G) (fun v : Env 1 => ∃ x ∈ S.labels G, ZFSet.pair x (v 0) ∈ R) := by
    apply Tower.bex hn (Term.param hl)
    exact (Term.param (sub hr)).relation (first _ 1) (first _ 0).weaken hn
  obtain ⟨Y,hy,hiff⟩ := test.separate hn (sub S.inside)
  have eq : Y = S.labels (e '' G) := by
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
      exact ⟨S.point _,S.code p,ZFSet.mem_range.mpr ⟨⟨p,hp⟩,rfl⟩,(heq _ _).mpr ⟨p,rfl,rfl⟩⟩
  rwa [← eq]

theorem transport_sub (h : TransitiveZF M) (he : S.GroundMap e)
    (hg : S.GroundGeneric G) : S.ext (e '' G) ⊆ S.ext G :=
  S.minimal h (S.generic_extension h hg) (S.includes h hg.1) (S.transport_labels h he hg)

theorem transport_ext (h : TransitiveZF M) (he : S.GroundMap e)
    (hg : S.GroundGeneric G) : S.ext (e '' G) = S.ext G := by
  refine Set.Subset.antisymm (S.transport_sub h he hg) ?_
  have hsub := S.transport_sub h (S.ground_inverse he) (S.transport_generic h he hg)
  have eq : e.symm '' (e '' G) = G := by
    rw [Set.image_image]
    simp
  rwa [eq] at hsub

theorem standard_truth (h : TransitiveZF M) (hg : S.GroundGeneric G) {n : ℕ}
    (φ : Formula n) {a : Env n} (ha : ∀ i, a i ∈ M) :
    φ.sat (S.ext G) a ↔ ∃ p ∈ G, S.evaluate φ (fun i => S.standard (a i)) (S.code p) := by
  simpa only [S.standard_value hg.1.inhabited] using
    S.truth h hg φ (a := fun i => S.standard (a i)) (fun i => S.standard_mem h (ha i))

/-- For any two conditions there are generics containing them whose
extensions coincide. The two filters themselves need not coincide. -/
theorem common_extension (h : TransitiveZF M) (hm : M.Countable)
    (hw : S.WeakHomogeneous) (p q : P) :
    ∃ U V : Set P, S.GroundGeneric U ∧ S.GroundGeneric V ∧ p ∈ U ∧ q ∈ V ∧ S.ext U = S.ext V := by
  obtain ⟨e,⟨r,hp,hq⟩,he⟩ := hw p q
  obtain ⟨K,hk,hr,_⟩ := S.generic_exists h hm r
  have hsym : S.GroundMap e.symm := S.ground_inverse he
  exact ⟨_,K,S.transport_generic h hsym hk,hk,
    ⟨e p,hk.1.upward hr hp,e.symm_apply_apply p⟩,hk.1.upward hr hq,S.transport_ext h hsym hk⟩

theorem weak_truth (h : TransitiveZF M) (hm : M.Countable) (hw : S.WeakHomogeneous)
    (hg : S.GroundGeneric G) (hh : S.GroundGeneric H) {n : ℕ}
    (φ : Formula n) {a : Env n} (ha : ∀ i, a i ∈ M) :
    φ.sat (S.ext G) a ↔ φ.sat (S.ext H) a := by
  have transfer {U V : Set P} (hu : S.GroundGeneric U) (hv : S.GroundGeneric V)
      (hφ : φ.sat (S.ext U) a) : φ.sat (S.ext V) a := by
    by_contra hn
    obtain ⟨p,_,hp⟩ := (S.standard_truth h hu φ ha).mp hφ
    obtain ⟨q,_,hq⟩ := (S.standard_truth h hv φ.neg ha).mp hn
    obtain ⟨X,Y,hx,hy,hp',hq',eq⟩ := S.common_extension h hm hw p q
    have ok := (S.standard_truth h hx φ ha).mpr ⟨p,hp',hp⟩
    have bad := (S.standard_truth h hy φ.neg ha).mpr ⟨q,hq',hq⟩
    rw [eq] at ok
    exact bad ok
  exact ⟨transfer hg hh,transfer hh hg⟩

end Idempotent_Ultrafilters.Universe.Site
