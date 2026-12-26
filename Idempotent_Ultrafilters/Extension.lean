module

public import Idempotent_Ultrafilters.ImageNames

/-! # A closure criterion for a transitive model of set theory -/

@[expose] public section

namespace Idempotent_Ultrafilters.ForcingName

open Set Formula

universe u

/-- Semantic closure conditions on an actual transitive set of sets.
The two schemes use all first-order membership formulas with finite tuples
of parameters. A power set is computed internally, not externally. -/
structure TransitiveZF (M : Set ZFSet.{u}) : Prop where
  transitive : ∀ {x y}, x ∈ M → y ∈ x → y ∈ M
  infinity : ZFSet.omega ∈ M
  pairing : ∀ x ∈ M, ∀ y ∈ M, ({x,y} : ZFSet.{u}) ∈ M
  unions : ∀ x ∈ M, ZFSet.sUnion x ∈ M
  power : ∀ x ∈ M, ∃ t ∈ M, ∀ y, y ∈ t ↔ y ∈ M ∧ y ⊆ x
  separates : Separate M
  replaces : Replaces M

namespace TransitiveZF

variable {M : Set ZFSet.{u}}

theorem empty (h : TransitiveZF M) : ∅ ∈ M :=
  h.transitive h.infinity ZFSet.omega_zero

theorem extensionality (h : TransitiveZF M) {x y} (hx : x ∈ M) (hy : y ∈ M)
    (he : ∀ z ∈ M, z ∈ x ↔ z ∈ y) : x = y :=
  ZFSet.ext fun z => ⟨fun a => (he z (h.transitive hx a)).mp a,
    fun a => (he z (h.transitive hy a)).mpr a⟩

theorem foundation (h : TransitiveZF M) {x} (hx : x ∈ M) (he : x ≠ ∅) :
    ∃ y ∈ M, y ∈ x ∧ x ∩ y = ∅ := by
  obtain ⟨y,hy,e⟩ := ZFSet.regularity x he
  exact ⟨y,h.transitive hx hy,hy,e⟩

end TransitiveZF

variable {P : Type u} [Preorder P] {D : Set (Name P)} {G : Set P}

/-- All assumptions are expressed on names and the order, before any
filter is chosen. The closure of a specified domain is not automatic. -/
structure ClosedNames (D : Set (Name P)) : Prop where
  hereditary : Hereditary D
  infinity : Name.fromPSet PSet.omega ∈ D
  pair : ∀ x ∈ D, ∀ y ∈ D, Name.pair x y ∈ D
  union : ∀ x ∈ D, Name.union x ∈ D
  power : ∀ x ∈ D, Name.power D x ∈ D
  cut : ∀ n (φ : Formula (n+1)) (e : Fin n → Name P), (∀ i, e i ∈ D) →
    ∀ x ∈ D, Name.cut D x φ e ∈ D
  image : ∀ n (φ : Formula (n+2)) (e : Fin n → Name P), (∀ i, e i ∈ D) →
    ∀ x ∈ D, ∃ y ∈ D, Name.ImageBook D φ e x y

theorem ClosedNames.extension (h : ClosedNames D) (hg : IsFilter G)
    (hm : Meets G (catalogue D)) : TransitiveZF (model D G) := by
  refine ⟨fun hx hy => h.hereditary.transitive hx hy,
    ⟨_,h.infinity,Name.val_fromPSet hg.inhabited _⟩,?_,?_,?_,
    separation h.hereditary hg hm h.cut,replacement h.hereditary hg hm h.image⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_,h.pair x hx y hy,Name.val_pair hg.inhabited x y⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,h.union x hx,Name.val_union hg x⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨_,mem_image_of_mem _ (h.power x hx),Name.mem_power h.hereditary hg hm hx ?_⟩
    intro y hy
    exact h.cut 1 (.mem 0 1) (fun _ => y) (fun _ => hy) x hx

theorem ClosedNames.exists_extension (h : ClosedNames D)
    (hd : D.Countable) (hc : ∀ x ∈ D, x.HC) (p : P) :
    ∃ G, IsFilter G ∧ p ∈ G ∧ Meets G (catalogue D) ∧
      (model D G).Countable ∧ TransitiveZF (model D G) := by
  obtain ⟨G,hg,hp,hm⟩ := exists_filter p (catalogue_countable hd hc) catalogue_dense
  exact ⟨G,hg,hp,hm,hd.image _,h.extension hg hm⟩

end Idempotent_Ultrafilters.ForcingName
