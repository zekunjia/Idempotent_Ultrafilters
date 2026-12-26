module

public import Idempotent_Ultrafilters.SamplePresentation
public import Idempotent_Ultrafilters.SampleSound
public import Idempotent_Ultrafilters.SampleBoardExists
public import Idempotent_Ultrafilters.SampleCharge
public import Idempotent_Ultrafilters.RelCoreCylinders

/-! # A large sound closed pair from a charged presentation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

open Law MeasureTheory Rel.Profile

theorem presentation_large (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K) {J : Mixed.Family} (hj : EndpointIdeal ((site h e.height).ext G) J)
    {x : V} (mx : x ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (φ : Formula 2)
    (he : ∀ z ∈ (site h e.height).ext G,
      z ∈ family J ↔ φ.sat ((site h e.height).ext G) (args x z))
    {ν : Measure Law.Sample} [IsProbabilityMeasure ν] {σ : ℕ → Words.Word} {F : Tests}
    (hf : ∀ i m, Measurable (fun s => F i s m))
    (hp : Sample.Presented D ((site h (h.transitive e.height ha)).ext (trace a G))
      ((site h e.height).ext G) ν σ F) :
    let W := (site h e.height).ext G
    ∃ P : Bool → V, (∀ b, P b ∈ W) ∧ (∀ b, Closed W P b) ∧ Sound W P J ∧
      1 / 2 < ν.real (event W P σ F) := by
  intro W
  obtain ⟨I,ord,ne,S,⟨C,hC,small⟩,t,complete,z,mz,ℓ,ml,entry,full,E,weights,
    ⟨A,ma,charge⟩,read⟩ := hp
  let m := stage_intermediate e h hg ha
  have mo := models e h hc hg
  have ga := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have cb := (site h (h.transitive e.height ha)).full_choice h ga.1 m.zf hc
  obtain ⟨L,mL,sign⟩ := m.sound_label hm hc hg hC small hj mx φ he t complete mz
  obtain ⟨d,ix,dz,dl,de⟩ := board_given e h hc hg ha S hC small t mz mL ml entry full
  obtain ⟨T,wt,branch,large⟩ := Sample.Board.compact (σ := σ) (F := F)
    m.zf cb (m.countable hm) mo.outer mo.choice (m.sub hg) ix weights
    (ix.affordable m.zf mo.outer (m.sub hg) ma charge)
    (by simpa only [Sample.Board.agrees,dz,de] using read)
  obtain ⟨P,wP,cl,el,_,mass⟩ := core_masses mo.outer mo.choice wt
  refine ⟨P,wP,cl,?_,(mass σ ν F hf).mpr ⟨1 / 4,by norm_num,?_⟩⟩
  · intro b X mx R mr r
    obtain ⟨U,mu,pass⟩ := branch b X mx R mr ((el b X mx R mr).mp r)
    exact sign d ix dz dl b X R U mu pass
  · intro n
    exact le_trans (by norm_num) (large n)

end Idempotent_Ultrafilters.Universe.Collapse
