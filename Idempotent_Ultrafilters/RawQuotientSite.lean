module

public import Idempotent_Ultrafilters.RawProductExt

/-!
# The quotient by an intermediate generic filter

Fix a name for the intermediate filter's labels. A condition remains
available when every member of the intermediate filter can still be
forced into the name by some refinement. The possibility relation is a
set in the original ground, so this restriction of the order is a site
over the intermediate extension. No uniform choice of refinements is used.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P Q : Type} [Preorder P] [Preorder Q]
  (S : Site M P) (T : Site M Q)
  {G : Set P} {H : Set Q} {x : V}

/-- The restricted order, indexed by a name in the original ground and
the actual filter in the intermediate extension. -/
def residue (x : V) (H : Set Q) : Set P :=
  {p | ∀ q ∈ H, ∃ r ≤ p, S.memberAt (S.code r) (S.standard (T.code q)) x}

theorem subset_residue (h : TransitiveZF M) (hg : S.GroundGeneric G)
    (hx : x ∈ M) (he : S.value G x = T.labels H) : G ⊆ S.residue T x H := by
  intro p hp q hq
  have hl := T.code_mem_labels hq
  rw [← he] at hl
  obtain ⟨u,hu,em⟩ := (S.product_atomic T h hg hx q).mp hl
  obtain ⟨r,_,erp,eru⟩ := hg.1.common hp hu
  have hm := S.standard_mem h (T.internal h q)
  exact ⟨r,erp,(S.member_iff h hm hx r).mpr
    (Assertion.stronger _ eru ((S.member_iff h hm hx u).mp em))⟩

theorem possibility_graph (h : TransitiveZF M) (hx : x ∈ M) :
    ∃ R ∈ M, ∀ p q, ZFSet.pair (S.code p) (T.code q) ∈ R ↔
      ∃ r ≤ p, S.memberAt (S.code r) (S.standard (T.code q)) x := by
  let F (a b : V) := ∃ c ∈ S.carrier, S.refines c a ∧ S.memberAt c (S.standard b) x
  have test : Definable M (fun v : Env 2 => F (v 0) (v 1)) := by
    unfold F
    apply Tower.bex h (Term.param S.inside)
    have c := first M 2
    exact (S.test c (first M 1).weaken).and
      (S.memberAt_def h c (S.standard_term h (first M 0).weaken.weaken) (Term.param hx))
  obtain ⟨R,hR,eR⟩ := relation_set h S.inside T.inside (R := F) test
  refine ⟨R,hR,?_⟩
  intro p q
  rw [eR]
  constructor
  · rintro ⟨a,_,b,_,⟨c,hc,hr,em⟩,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    obtain ⟨r,rfl⟩ := (S.elements _).mp hc
    exact ⟨r,(S.law _ _).mp hr,em⟩
  · rintro ⟨r,hr,em⟩
    exact ⟨_,S.point p,_,T.point q,⟨_,S.point r,(S.law _ _).mpr hr,em⟩,rfl⟩

theorem residue_carrier (h : TransitiveZF M) (hh : T.GroundGeneric H) (hx : x ∈ M) :
    ∃ C ∈ T.ext H, ∀ z, z ∈ C ↔ ∃ p : S.residue T x H, S.code p.val = z := by
  have hn := T.generic_extension h hh
  have hs := T.includes h hh.1
  obtain ⟨R,hR,eR⟩ := S.possibility_graph T h hx
  have test : Definable (T.ext H) fun v : Env 1 =>
      ∀ b ∈ T.labels H, ZFSet.pair (v 0) b ∈ R := by
    apply Tower.ball hn (Term.param (T.generic_mem h hh.1))
    exact (Term.param (hs hR)).relation (first _ 0).weaken (first _ 1) hn
  obtain ⟨C,hC,eC⟩ := test.separate hn (hs S.inside)
  refine ⟨C,hC,?_⟩
  intro z
  rw [eC]
  constructor
  · rintro ⟨hz,he⟩
    obtain ⟨p,rfl⟩ := (S.elements _).mp hz
    exact ⟨⟨p,fun q hq => (eR p q).mp (he _ (T.code_mem_labels hq))⟩,rfl⟩
  · rintro ⟨p,rfl⟩
    refine ⟨S.point p.val,?_⟩
    intro b hb
    obtain ⟨q,rfl⟩ := ZFSet.mem_range.mp hb
    exact (eR _ _).mpr (p.property q.val q.property)

noncomputable def quotient (h : TransitiveZF M) (hh : T.GroundGeneric H) (hx : x ∈ M) :
    Site (T.ext H) (S.residue T x H) where
  carrier := (S.residue_carrier T h hh hx).choose
  inside := (S.residue_carrier T h hh hx).choose_spec.1
  elements := (S.residue_carrier T h hh hx).choose_spec.2
  code p := S.code p.val
  inj := fun _ _ e => Subtype.ext (S.inj e)
  refines := (S.rebase h (T.generic_extension h hh) (T.includes h hh.1)).refines
  law p q := (S.rebase h (T.generic_extension h hh) (T.includes h hh.1)).law p.val q.val
  test := (S.rebase h (T.generic_extension h hh) (T.includes h hh.1)).test

theorem quotient_sub (h : TransitiveZF M) (hh : T.GroundGeneric H) (hx : x ∈ M) :
    (S.quotient T h hh hx).carrier ⊆ S.carrier := by
  intro z hz
  obtain ⟨p,rfl⟩ := ((S.quotient T h hh hx).elements _).mp hz
  exact S.point p.val

end Idempotent_Ultrafilters.Universe.Site
