module

public import Idempotent_Ultrafilters.MassAtlas

/-! # Compiling event-valued labels to ground tables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName

variable {M : Set V} {d : Space M}

/-- Ground refinement pairs represent membership in every event indexed by
the given domain. The filter need not be generic or even directed. -/
theorem event_table (d : Space M) {A : V} (ha : A ∈ M)
    {F : V → V} (hf : Endomap M F) :
    ∃ T ∈ M, ∀ H : Set d.P, ∀ a ∈ A, d.Event (F a) →
      (SampleNames.Hit d.site H T a ↔ d.Hit H (F a)) := by
  obtain ⟨T,ht,et⟩ := relation_set d.model d.site.inside ha
    (R := fun x a => d.site.refines x (F a))
    (d.site.test (first M 1) (hf (Term.var M (1 : Fin 2))))
  refine ⟨T,ht,?_⟩
  intro H a ea ev
  refine exists_congr fun p => and_congr_right fun _ => ?_
  have ep : Stream d.C d.w (d.site.code p) := (d.unpack p).stream
  rw [et,below_iff d.model d.alg d.charge ep ev.2]
  constructor
  · rintro ⟨x,_,y,_,le,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact le
  · exact fun le => ⟨_,d.site.point p,_,ea,le,rfl⟩

theorem Atlas.code (L : d.Atlas) :
    ∃ N : SampleNames d.site, N.labels = L.labels ∧
      ∀ H : Set d.P, ∀ a ∈ L.labels,
        (SampleNames.Hit d.site H N.yes a ↔ d.Hit H (L.yes a)) ∧
        ∀ i, (i ∈ N.row H a ↔ d.Hit H (L.row a i)) := by
  obtain ⟨Y,hy,ey⟩ := d.event_table L.inside (F := L.yes) L.yes_term
  obtain ⟨D,hd,ed⟩ := cross_mem d.model L.inside d.model.infinity
  let f (x : V) := L.row (leftPart x) (num (rightPart x))
  have hf : Endomap M f := fun a => L.row_term (a.leftPart d.model)
    ((a.rightPart d.model).num d.model)
  obtain ⟨T,ht,et⟩ := d.event_table hd (F := f) hf
  refine ⟨⟨L.labels,Y,T,L.inside,hy,ht⟩,rfl,?_⟩
  intro H a ea
  refine ⟨ey H a ea (L.event a ea).1,?_⟩
  intro i
  have e : f (ZFSet.pair a (nat i)) = L.row a i := by
    simp only [f,leftPart_pair,rightPart_pair,num_nat]
  have r := et H _ ((ed _).mpr ⟨_,ea,_,nat_mem_omega i,rfl⟩)
  rw [e] at r
  exact r ((L.event a ea).2 i)

end Idempotent_Ultrafilters.Universe.Mass.Space
