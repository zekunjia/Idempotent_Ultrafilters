module

public import Idempotent_Ultrafilters.SampleSign
public import Idempotent_Ultrafilters.SampleBoardCode
public import Idempotent_Ultrafilters.SampleBoardRealize

/-! # Soundness of an internal branch through a sample presentation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

open Law

variable {e : InaccessibleCut M D K} {h : TransitiveZF M}
    {I : Type} [Preorder I] {S : Site N I} {J : Mixed.Family}

/-- A single ground set of positive conditions works for all generic
readings of the chosen label and all their realizers in the outer model. -/
theorem Intermediate.sound_reading (m : Intermediate e h G N)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {C : V} (mc : C ∈ D) (small : S.carrier ⊆ C)
    (hj : EndpointIdeal ((site h e.height).ext G) J)
    {x : V} (mx : x ∈ N) (φ : Formula 2)
    (he : ∀ z ∈ (site h e.height).ext G,
      z ∈ family J ↔ φ.sat ((site h e.height).ext G) (args x z))
    (t : SampleNames S) (complete : t.Complete) {z : V} (mz : z ∈ t.labels) :
    let W := (site h e.height).ext G
    ∃ L ∈ N, ∀ H, S.GroundGeneric H → S.labels H ∈ W →
      ∀ (F : Tests) (s : Law.Sample), t.Reads H F s →
      ∀ b : Bool, ((∃ p ∈ H, S.code p ∈ L) ↔ b = true) →
      ∀ Y ∈ reals W, Realizes F s Y → SignedCylinder J (t.row H z) Y b := by
  intro W
  obtain ⟨u,mu,eu⟩ := t.response_name m.zf mz
  obtain ⟨L,ml,el⟩ := m.signs hm hc hg mc small mx φ he mu
  refine ⟨_,ml true,?_⟩
  intro H hh labels F s read b bit Y my realizer
  have ext := m.extend hc hg S mc small hh labels
  have ma := t.row_mem m.zf hh mz
  obtain ⟨mw,fw,ls⟩ := t.realized m.zf hh read complete realizer
  obtain ⟨q,pq⟩ := ext.pinned_stage hm hc hg J hj x (S.includes m.zf hh.1 mx) φ he _ mw fw
  have py := ls.pseudo realizer
  apply pq.signed ext.zf ma my py
  have sign := el H hh labels _ mw _ ma (eu H hh F s read) true
  have e' := sign.trans (show (_ ↔ true = true) ↔ _ from ⟨fun v => v.mpr rfl,fun v => iff_of_true v rfl⟩)
  refine Iff.trans ?_ (e'.symm.trans bit)
  exact ⟨fun a => ⟨Y,my,py,(pq.decides _ ma Y my py).mp a⟩,
    fun ⟨X,mX,px,c⟩ => (pq.decides _ ma X mX px).mpr c⟩

/-- A passing board determines a reading; soundness only requires a
sign on branches which admit a realizer. -/
theorem Intermediate.sound_label (m : Intermediate e h G N)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {C : V} (mc : C ∈ D) (small : S.carrier ⊆ C)
    (hj : EndpointIdeal ((site h e.height).ext G) J)
    {x : V} (mx : x ∈ N) (φ : Formula 2)
    (he : ∀ z ∈ (site h e.height).ext G,
      z ∈ family J ↔ φ.sat ((site h e.height).ext G) (args x z))
    (t : SampleNames S) (complete : t.Complete) {z : V} (mz : z ∈ t.labels) :
    let W := (site h e.height).ext G
    ∃ L ∈ N, ∀ d : Sample.Board t, d.Indexed W → d.maskLabel = z → d.positive = L →
      ∀ b A R, ∀ U ∈ reals W, d.diagram.Pass b A R U → Supports J W b A R := by
  intro W
  obtain ⟨L,ml,sign⟩ := m.sound_reading hm hc hg mc small hj mx φ he t complete mz
  refine ⟨L,ml,?_⟩
  intro d ix dz dl b A R U mu pass Y my yi tail
  obtain ⟨hh,bit,ea,F,s,read,agree⟩ := Sample.Board.recover m.zf pass
  have labels := ix.labels_mem (models e h hc hg).outer mu
  rw [dl] at bit
  rw [ea,dz]
  apply sign _ hh labels F s read b bit Y my
  refine ⟨yi,fun i => ?_⟩
  obtain ⟨n,k⟩ := tail i
  exact ⟨n,fun j hj e => (agree i j).mp (k j hj e)⟩

end Idempotent_Ultrafilters.Universe.Collapse
