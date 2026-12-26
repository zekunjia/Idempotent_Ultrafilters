module

public import Idempotent_Ultrafilters.RawPathBase
public import Idempotent_Ultrafilters.RawPair

/-!
# Internal tables for forced activity and transitions

Activity tests membership of a state name. A transition tests membership
of an ordered-pair name, while the table is indexed by the ordinary
ordered pair of the two raw names. Both tables are independent of the
evaluating filter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

theorem active_table (h : TransitiveZF M) {B X : V} (hb : B ∈ M) (hx : X ∈ M) :
    ∃ E ∈ M, ∀ (p : P) x, x ∈ B →
      (ActiveAt E (S.code p) x ↔ ((S.unpack x).membership (S.unpack X)).forces p) := by
  obtain ⟨E,he,hr⟩ := relation_set h S.inside hb (R := fun p x => S.memberAt p x X)
    (S.memberAt_def h (first M 1) (first M 0).weaken (Term.param hx))
  refine ⟨E,he,fun p x hxb => ?_⟩
  rw [← (S.atoms h).mem p _ (h.transitive hb hxb) _ hx,ActiveAt,hr]
  constructor
  · rintro ⟨a,_,b,_,hmem,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact hmem
  · exact fun hm => ⟨_,S.point p,x,hxb,hm,rfl⟩

theorem step_table (h : TransitiveZF M) {B R : V} (hb : B ∈ M) (hr : R ∈ M) :
    ∃ T ∈ M, ∀ (p : P) x, x ∈ B → ∀ y ∈ B,
      EdgeAt T (S.code p) x y ↔
        ((S.unpack (S.orderedName x y)).membership (S.unpack R)).forces p := by
  let Q (a z : V) := ∃ x ∈ B, ∃ y ∈ B,
    ZFSet.pair x y = z ∧ S.memberAt a (S.orderedName x y) R
  have hd : Definable M (fun v : Env 2 => Q (v 0) (v 1)) := by
    unfold Q
    apply Tower.bex h (Term.param hb)
    apply Tower.bex h (Term.param hb)
    let x := (first M 2).weaken
    let y := first M 3
    let a := (first M 1).weaken.weaken
    let z := (first M 0).weaken.weaken.weaken
    exact ((x.pair y h).eq z).and (S.memberAt_def h a
      (S.orderedName_term h x y) (Term.param hr))
  obtain ⟨D,hD,hpair⟩ := cross_mem h hb hb
  obtain ⟨T,hT,he⟩ := relation_set h S.inside hD (R := Q) hd
  refine ⟨T,hT,fun p x hx y hy => ?_⟩
  have hm : S.orderedName x y ∈ M :=
    (S.orderedName_term h (Term.param (n := 0) (h.transitive hb hx))
      (Term.param (h.transitive hb hy))).closed Fin.elim0 (fun i => Fin.elim0 i)
  rw [← (S.atoms h).mem p _ hm _ hr,EdgeAt,he]
  constructor
  · rintro ⟨a,_,z,_,⟨u,_,v,_,rfl,hmem⟩,e⟩
    rw [ZFSet.pair_inj,ZFSet.pair_inj] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact hmem
  · exact fun hmem => ⟨_,S.point p,_,(hpair _).mpr ⟨x,hx,y,hy,rfl⟩,
      ⟨x,hx,y,hy,rfl,hmem⟩,rfl⟩

end Idempotent_Ultrafilters.Universe.Site
