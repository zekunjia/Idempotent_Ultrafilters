module

public import Idempotent_Ultrafilters.MassAtlasCode
public import Idempotent_Ultrafilters.SampleCardTwins

/-! # Coverage of ground names by a complete row system -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName Set

variable {M : Set V} {d : Space M} {A B U s t : V}

variable {L : d.Atlas} {z : V} {w : Mixed.Family}

theorem Least.congr (e : d.Least A s) (ht : d.Event t)
    (a : Below d.w s t) (b : Below d.w t s) (ok : ∀ u ∈ A, d.Event u) :
    d.Least A t :=
  ⟨ht,fun u hu => (e.2.1 u hu).trans a d.model d.alg d.charge (ok _ hu).2 e.1.2 ht.2,
   fun u eu up => b.trans (e.2.2 u eu up) d.model d.alg d.charge ht.2 e.1.2 eu.2⟩

theorem Atlas.covers (L : d.Atlas) (hc : InternalChoice M)
    {T : V} (mt : T ∈ M) :
    ∃ a ∈ L.labels, ∀ H, d.site.GroundGeneric H → ∀ i,
      d.Hit H (L.row a i) ↔ SampleNames.Hit d.site H T (nat i) := by
  obtain ⟨f,mf,sup⟩ := d.rows hc mt
  obtain ⟨a,ma,eq⟩ := L.complete f mf (fun i => (sup i).1)
  refine ⟨a,ma,?_⟩
  intro H hg i
  have e := (sup i).congr ((L.event a ma).2 i) (eq i).2 (eq i).1 (d.sectionSet_event T i)
  have sub : d.sectionSet T i ⊆ d.site.carrier := by
    unfold sectionSet Site.region
    exact fun _ hx => (ZFSet.mem_sep.mp hx).1
  simpa only [code_sectionSet,SampleNames.Hit] using d.hit_least (d.sectionSet_mem mt i) sub e hg

theorem Atlas.Paired.names (p : L.Paired z w) (hc : InternalChoice M) (mz : z ∈ L.labels) :
    ∃ t : SampleNames d.site, t.labels = L.labels ∧ t.Complete ∧ Sample.Card.Twins t z w := by
  obtain ⟨t,el,read⟩ := L.code
  refine ⟨t,el,?_,?_⟩
  · intro T mt _
    obtain ⟨a,ma,eq⟩ := L.covers hc mt
    exact ⟨a,el.symm ▸ ma,fun H hg i => ((read H a ma).2 i).trans (eq H hg i)⟩
  · intro X hx A ha
    obtain ⟨H,H',g,g',e,together⟩ := p X hx A ha
    have mask (G) : t.row G z = {i | d.Hit G (L.row z i)} := Set.ext (read G z mz).2
    refine ⟨H,H',g,g',by rw [mask,mask,e],?_⟩
    intro F sub k
    rw [el] at sub
    obtain ⟨m,le,mem,r⟩ := together F sub k
    refine ⟨m,le,mem,?_⟩
    intro a ma
    have link (G) : Sample.Card.correct t G a m ↔ L.Correct G a m :=
      iff_congr (read G a (sub _ ma)).1 ((read G a (sub _ ma)).2 m)
    exact ⟨(link H).mpr (r a ma).1,(link H').mpr (r a ma).2⟩

end Idempotent_Ultrafilters.Universe.Mass.Space
