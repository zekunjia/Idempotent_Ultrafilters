module

public import Idempotent_Ultrafilters.PureSeed
public import Idempotent_Ultrafilters.RawGather

/-!
# From seed parameters to a well-ordered cover with real tags

Collection bounds the pure indices needed for a given set of parameters.
Separation removes any extraneous indices before the bound is ordered.
We retain all available codes, so no choice of a code for each parameter
is involved.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

def SeedCover (M : Set V) : Prop :=
  ∀ A ∈ M, ∃ B ∈ M, (∀ x ∈ B, x ∈ seedParams M) ∧
    ∃ F ∈ M, Functional F ∧ ∀ y ∈ A, ∃ x ∈ B, ZFSet.pair x y ∈ F

namespace SeedCover

variable {M : Set V} {C : V → V → V → Prop}

/-- A code may be nonunique. It is decoding that must be single valued. -/
structure Coding (M : Set V) (C : V → V → V → Prop) : Prop where
  definable : ∀ {k : ℕ} {w t y : Env k → V}, Term M w → Term M t → Term M y →
    Definable M (fun v => C (w v) (t v) (y v))
  unique : ∀ {w t x y : V}, w ∈ M → t ∈ M → x ∈ M → y ∈ M → C w t x → C w t y → x = y
  pure : ∀ {w t x : V}, w ∈ M → t ∈ M → x ∈ M → C w t x → PureSeed w
  total : ∀ {x : V}, x ∈ M ∩ seedParams M → ∃ w ∈ M, ∃ X ∈ reals M, C w (real X) x

theorem Coding.indices (hc : Coding M C) (h : TransitiveZF M) {B : V} (hb : B ∈ M)
    (hs : ∀ x ∈ B, x ∈ seedParams M) :
    ∃ W ∈ M, (∀ w ∈ W, PureSeed w) ∧ ∀ x ∈ B, ∃ w ∈ W, ∃ X ∈ reals M, C w (real X) x := by
  let R (x w : V) := ∃ t ∈ family (reals M), C w t x
  have hd {k : ℕ} {x w : Env k → V} (hx : Term M x) (hw : Term M w) :
      Definable M (fun v => R (x v) (w v)) := by
    unfold R
    apply Tower.bex h (Term.param (reals_mem h))
    exact hc.definable hw.weaken (first M k) hx.weaken
  have he (x : V) (hx : x ∈ B) : ∃ w ∈ M, R x w := by
    obtain ⟨w,hw,X,hX,e⟩ := hc.total ⟨h.transitive hb hx,hs x hx⟩
    exact ⟨w,hw,_,mem_family.mpr hX,e⟩
  obtain ⟨D,hd',hD⟩ := collect h (R := R) (hd (Term.var M 1) (first M 1)) hb he
  have hp : Definable M (fun v : Env 1 => ∃ x ∈ B, R x (v 0)) := by
    apply Tower.bex h (Term.param hb)
    exact hd (first M 1) (first M 0).weaken
  obtain ⟨W,hw,hW⟩ := hp.separate h hd'
  refine ⟨W,hw,?_,?_⟩
  · intro w ew
    obtain ⟨_,x,hx,t,ht,e⟩ := (hW w).mp ew
    exact hc.pure (h.transitive hw ew) (h.transitive (reals_mem h) ht) (h.transitive hb hx) e
  · intro x hx
    obtain ⟨w,ew,r⟩ := hD x hx
    refine ⟨w,(hW w).mpr ⟨ew,x,hx,r⟩,?_⟩
    obtain ⟨t,ht,e⟩ := r
    obtain ⟨X,hX,rfl⟩ := mem_family_iff.mp ht
    exact ⟨X,hX,e⟩

theorem cover_of_coding (sc : SeedCover M) (h : TransitiveZF M)
    (ho : ∀ {W : V}, W ∈ M → (∀ w ∈ W, PureSeed w) → ∃ L ∈ M, IndexOrder M W L)
    (hc : Coding M C) : Cover M := by
  intro A ha
  obtain ⟨B,hb,hs,F,hf,hfun,onto⟩ := sc A ha
  obtain ⟨W,hw,hp,hcodes⟩ := hc.indices h hb hs
  obtain ⟨L,hl,horder⟩ := ho hw hp
  obtain ⟨D,hd,bound⟩ := Fusion.bound h hw (reals_mem h)
  let R (z y : V) := ∃ w ∈ W, ∃ t ∈ family (reals M), ∃ x ∈ B,
    z = ZFSet.pair w t ∧ C w t x ∧ ZFSet.pair x y ∈ F
  have hr : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    unfold R
    apply Tower.bex h (Term.param hw)
    apply Tower.bex h (Term.param (reals_mem h))
    apply Tower.bex h (Term.param hb)
    have z := (first M 1).weaken.weaken.weaken
    have y := (Term.var M (1 : Fin 2)).weaken.weaken.weaken
    have w := (first M 2).weaken.weaken
    have t := (first M 3).weaken
    have x := first M 4
    exact (z.eq (w.pair t h)).and ((hc.definable w t x).and ((Term.param hf).relation x y h))
  obtain ⟨G,hg,he⟩ := relation_set h hd ha (R := R) hr
  have law (z y : V) : ZFSet.pair z y ∈ G ↔ z ∈ D ∧ y ∈ A ∧ R z y := by
    rw [he]
    constructor
    · rintro ⟨p,hp,q,hq,r,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact ⟨hp,hq,r⟩
    · exact fun ⟨hz,hy,r⟩ => ⟨z,hz,y,hy,r,rfl⟩
  refine ⟨W,hw,L,hl,horder,G,hg,?_,?_⟩
  · intro z y y' hy hy'
    obtain ⟨_,_,w,ew,t,et,x,ex,rfl,c,p⟩ := (law _ _).mp hy
    obtain ⟨_,_,w',_,t',_,x',ex',e,c',p'⟩ := (law _ _).mp hy'
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    have eq := hc.unique (h.transitive hw ew) (h.transitive (reals_mem h) et)
      (h.transitive hb ex) (h.transitive hb ex') c c'
    subst x'
    exact hfun p p'
  · intro y hy
    obtain ⟨x,hx,p⟩ := onto y hy
    obtain ⟨w,ew,X,hX,c⟩ := hcodes x hx
    have e := mem_family.mpr hX
    exact ⟨w,ew,X,hX,(law _ _).mpr ⟨bound w ew _ e,hy,w,ew,_,e,x,hx,rfl,c,p⟩⟩

end SeedCover

end Idempotent_Ultrafilters.Universe
