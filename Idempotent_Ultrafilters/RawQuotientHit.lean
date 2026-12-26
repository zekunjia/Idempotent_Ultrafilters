module

public import Idempotent_Ultrafilters.RawQuotientSite

/-!
# Lifting dense requirements from an intermediate extension

An original condition is good if it forces an intermediate condition
into the first name, and that intermediate condition forces a weaker
original condition into the second name. This is a ground test. Actual
density in the intermediate extension suffices to refine every member
of the original generic to a good condition. A ground decision then
gives a good condition in the generic itself.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P Q : Type} [Preorder P] [Preorder Q]
  (S : Site M P) (T : Site M Q)
  {G : Set P} {H : Set Q} {x y : V}

/-- If a ground-definable requirement can be met below each member
of a generic, the generic meets it. No global density is needed. -/
theorem hit_of_refinable (h : TransitiveZF M) (hg : S.GroundGeneric G)
    {F : V → Prop} (hf : Definable M (fun v : Env 1 => F (v 0)))
    (hr : ∀ p ∈ G, ∃ r ≤ p, F (S.code r)) : ∃ r ∈ G, F (S.code r) := by
  have test : Definable M (fun v : Env 1 =>
      F (v 0) ∨ ¬ ∃ a ∈ S.carrier, S.refines a (v 0) ∧ F a) := by
    apply hf.or
    apply Definable.neg
    apply Tower.bex h (Term.param S.inside)
    exact (S.test (first M 1) (first M 0).weaken).and (hf.reindex (fun _ => 0))
  obtain ⟨D,hD,eD⟩ := test.separate h S.inside
  have hd : Dense {p | S.code p ∈ D} := by
    intro p
    by_cases e : ∃ a ∈ S.carrier, S.refines a (S.code p) ∧ F a
    · obtain ⟨a,ha,ep,ea⟩ := e
      obtain ⟨r,rfl⟩ := (S.elements _).mp ha
      exact ⟨r,(eD _).mpr ⟨ha,Or.inl ea⟩,(S.law _ _).mp ep⟩
    · exact ⟨p,(eD _).mpr ⟨S.point p,Or.inr e⟩,le_rfl⟩
  obtain ⟨p,hp,hpd⟩ := hg.2 D hD hd
  obtain ⟨r,erp,er⟩ := hr p hp
  exact ⟨p,hp,((eD _).mp hpd).2.resolve_right fun e =>
    e ⟨_,S.point r,(S.law _ _).mpr erp,er⟩⟩

def LiftHit (x y r : V) :=
  ∃ a ∈ S.carrier, ∃ b ∈ T.carrier,
    S.refines r a ∧ S.memberAt r (S.standard b) x ∧ T.memberAt b (T.standard a) y

theorem lift_hit_def (h : TransitiveZF M) (hx : x ∈ M) (hy : y ∈ M) :
    Definable M (fun v : Env 1 => S.LiftHit T x y (v 0)) := by
  unfold LiftHit
  apply Tower.bex h (Term.param S.inside)
  apply Tower.bex h (Term.param T.inside)
  have r := (first M 0).weaken.weaken
  have a := (first M 1).weaken
  have b := first M 2
  exact (S.test r a).and
    ((S.memberAt_def h r (S.standard_term h b) (Term.param hx)).and
      (T.memberAt_def h b (T.standard_term h a) (Term.param hy)))

theorem quotient_hit (h : TransitiveZF M) (hg : S.GroundGeneric G) (hh : T.GroundGeneric H)
    (hx : x ∈ M) (he : S.value G x = T.labels H)
    {D : V} (hd : D ∈ T.ext H) (den : Dense {p : S.residue T x H | S.code p.val ∈ D}) :
    ∃ p : S.residue T x H, p.val ∈ G ∧ S.code p.val ∈ D := by
  obtain ⟨y,hy,rfl⟩ := (T.mem_ext _ _).mp hd
  have sub := S.subset_residue T h hg hx he
  have refine_hit : ∀ p ∈ G, ∃ r ≤ p, S.LiftHit T x y (S.code r) := by
    intro p hp
    obtain ⟨a,ha,hap⟩ := den ⟨p,sub hp⟩
    obtain ⟨q,hq,hqa⟩ := (T.product_atomic S h hh hy a.val).mp ha
    obtain ⟨r,hra,hrq⟩ := a.property q hq
    exact ⟨r,hra.trans hap,_,S.point a.val,_,T.point q,(S.law _ _).mpr hra,hrq,hqa⟩
  obtain ⟨r,hr,u,hu,v,hv,eru,erv,evu⟩ :=
    S.hit_of_refinable h hg (F := S.LiftHit T x y) (S.lift_hit_def T h hx hy) refine_hit
  obtain ⟨a,rfl⟩ := (S.elements _).mp hu
  obtain ⟨q,rfl⟩ := (T.elements _).mp hv
  have ha := hg.1.upward hr ((S.law _ _).mp eru)
  have hv' := (S.product_atomic T h hg hx q).mpr ⟨r,hr,erv⟩
  rw [he] at hv'
  obtain ⟨b,eb⟩ := ZFSet.mem_range.mp hv'
  have hq : q ∈ H := (T.inj eb) ▸ b.property
  exact ⟨⟨a,sub ha⟩,ha,(T.product_atomic S h hh hy a).mpr ⟨q,hq,evu⟩⟩

theorem quotient_generic (h : TransitiveZF M) (hg : S.GroundGeneric G) (hh : T.GroundGeneric H)
    (hx : x ∈ M) (he : S.value G x = T.labels H) :
    (S.quotient T h hh hx).GroundGeneric (Subtype.val ⁻¹' G) := by
  have sub := S.subset_residue T h hg hx he
  refine ⟨⟨?_,?_,?_⟩,fun _ hd den => S.quotient_hit T h hg hh hx he hd den⟩
  · obtain ⟨p,hp⟩ := hg.1.inhabited
    exact ⟨⟨p,sub hp⟩,hp⟩
  · intro p q hp epq
    exact hg.1.upward (show p.val ∈ G from hp) epq
  · intro p q hp hq
    obtain ⟨r,hr,erp,erq⟩ := hg.1.common (show p.val ∈ G from hp) (show q.val ∈ G from hq)
    exact ⟨⟨r,sub hr⟩,hr,erp,erq⟩

end Idempotent_Ultrafilters.Universe.Site
