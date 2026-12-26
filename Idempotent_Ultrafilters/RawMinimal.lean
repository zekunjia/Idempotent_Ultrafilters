module

public import Idempotent_Ultrafilters.RawMinimalCert

/-!
# Minimality of raw-name extensions

Evaluation of a name is definable over any transitive model containing
the name and the set of enabled labels. Thus every transitive model of
ZF containing the ground and that set contains the whole extension.
Neither genericity nor the filter laws are required for this direction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName Valuation

variable {M N D : Set V} {P : Type} [Preorder P] (S : Site M P)
    {G : Set P} {x y : V}

noncomputable def labels (G : Set P) := ZFSet.range (fun p : G => S.code p.val)

theorem active_iff (G : Set P) (x u : V) :
    Active (S.labels G) x u ↔ ∃ p ∈ G, ZFSet.pair (S.code p) u ∈ x := by
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨p.val,p.property,e⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨_,ZFSet.mem_range.mpr ⟨⟨p,hp⟩,rfl⟩,e⟩

theorem mem_by_active (G : Set P) (x z : V) :
    z ∈ S.value G x ↔ ∃ u, Active (S.labels G) x u ∧ S.value G u = z := by
  rw [S.mem_value]
  constructor
  · rintro ⟨p,hp,u,hu,rfl⟩
    exact ⟨u,(S.active_iff G x u).mpr ⟨p,hp,hu⟩,rfl⟩
  · rintro ⟨u,e,rfl⟩
    obtain ⟨p,hp,hu⟩ := (S.active_iff G x u).mp e
    exact ⟨p,hp,u,hu,rfl⟩

private theorem active_sub {H a u : V} (e : Active H a u) : u ∈ subs a := by
  obtain ⟨_,_,he⟩ := e
  exact child he

/-- A simulation determines the values of all names that it relates,
with no need to assume that the simulation itself is functional. -/
theorem valuation_correct (hN : TransitiveZF N) (hx : x ∈ N)
    (hc : Valuation.Certified N (S.labels G) x y) : y = S.value G x := by
  induction x using wf.induction generalizing y with
  | h x ih =>
    have step := hc.step hN
    have close := hN.unions _ (hN.unions _ hx)
    apply ZFSet.ext
    intro z
    rw [S.mem_by_active]
    constructor
    · intro hz
      obtain ⟨u,hu,e,c⟩ := step.2 z hz
      exact ⟨u,e,(ih u (child_lt (active_sub e)) hu c).symm⟩
    · rintro ⟨u,e,rfl⟩
      have hu := hN.transitive close (active_sub e)
      obtain ⟨v,hv,c⟩ := step.1 u hu e
      rwa [← ih u (child_lt (active_sub e)) hu c]

/-- At each stage, first separate the enabled children, then apply
replacement to their uniquely certified outputs. The source domain D
may be the target model itself or a smaller transitive ground. -/
theorem valuation_certified (hD : TransitiveZF D) (hN : TransitiveZF N)
    (hs : D ⊆ N) (hg : S.labels G ∈ N) (hx : x ∈ D) :
    S.value G x ∈ N ∧ Valuation.Certified N (S.labels G) x (S.value G x) := by
  induction x using wf.induction with
  | h x ih =>
    have sub := hD.unions _ (hD.unions _ hx)
    have hd := active_def hN hg (Term.param (hs hx)) (first N 0)
    obtain ⟨A,hA,he⟩ := hd.separate hN (hs sub)
    have active (u : V) : u ∈ A ↔ Active (S.labels G) x u :=
      (he u).trans (and_iff_right_of_imp active_sub)
    have ready (u : V) (hu : u ∈ A) :=
      ih u (child_lt (active_sub ((active u).mp hu))) (hD.transitive sub ((he u).mp hu).1)
    have unique (u : V) (hu : u ∈ A) :
        ∃! v, v ∈ N ∧ Valuation.Certified N (S.labels G) u v :=
      ⟨_,ready u hu,fun _ hv => S.valuation_correct hN (hN.transitive hA hu) hv.2⟩
    have hd' := Valuation.certified_def hN hg (first N 0).weaken (first N 1)
    obtain ⟨B,hB,himage⟩ := hd'.replace hN hA unique
    have eq : B = S.value G x := by
      apply ZFSet.ext
      intro z
      rw [himage,S.mem_by_active]
      constructor
      · rintro ⟨_,u,hu,e⟩
        exact ⟨u,(active u).mp hu,(S.valuation_correct hN (hN.transitive hA hu) e).symm⟩
      · rintro ⟨u,e,rfl⟩
        have hu := (active u).mpr e
        exact ⟨(ready u hu).1,u,hu,(ready u hu).2⟩
    subst B
    refine ⟨hB,Valuation.certify hN hg (hs hx) hB ⟨?_,?_⟩⟩
    · intro u _ e
      exact ⟨_,(S.mem_by_active _ _ _).mpr ⟨u,e,rfl⟩,(ready u ((active u).mpr e)).2⟩
    · intro z hz
      obtain ⟨u,e,rfl⟩ := (S.mem_by_active _ _ _).mp hz
      have hu := (active u).mpr e
      exact ⟨u,hN.transitive hA hu,e,(ready u hu).2⟩

theorem value_term (hN : TransitiveZF N) (hg : S.labels G ∈ N)
    {k : ℕ} {a : Env k → V} (ha : Term N a) :
    Term N (fun v => S.value G (a v)) := by
  have ready (v : Env k) (hv : ∀ i, v i ∈ N) :=
    S.valuation_certified hN hN (Set.Subset.refl N) hg (ha.closed v hv)
  apply Term.of_graph fun v hv => (ready v hv).1
  apply (Valuation.certified_def hN hg ha.weaken (first N k)).congr
  intro v hv
  have hm : ∀ i, drop v i ∈ N := fun i => hv i.succ
  exact ⟨fun e => S.valuation_correct hN (ha.closed _ hm) e,
    fun e => e.symm ▸ (ready _ hm).2⟩

theorem minimal (h : TransitiveZF M) {G : Set P} {N : Set V} (hN : TransitiveZF N)
    (hs : M ⊆ N) (hg : ZFSet.range (fun p : G => S.code p.val) ∈ N) : S.ext G ⊆ N := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (S.mem_ext G z).mp hz
  exact (S.valuation_certified h hN hs hg hx).1

end Idempotent_Ultrafilters.Universe.Site
