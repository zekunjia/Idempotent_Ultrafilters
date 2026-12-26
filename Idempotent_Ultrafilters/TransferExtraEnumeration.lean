module

public import Idempotent_Ultrafilters.MassBoundSupply
public import Idempotent_Ultrafilters.MassRealize
public import Idempotent_Ultrafilters.CollapseMassSize
public import Idempotent_Ultrafilters.InnerSmall
public import Idempotent_Ultrafilters.SampleBoardExists

/-! # Enumerating all labels and their mask translates in the collapse -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Collapse

variable {M D N : Set V} {K : V} {G : Set (P K)}
  {v : Mixed.Family} {R : Set ℕ}

theorem enumerate (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (m : Intermediate e h G N) (d : System N ((site h e.height).ext G) v R) :
    let W := (site h e.height).ext G
    (∃ f : ℕ → Member d.B, omegaGraph (fun i => (f i).val) ∈ W ∧ Function.Surjective f) ∧
    (∃ g : ℕ → Member (masks N) × Member d.B,
      omegaGraph (fun i => ZFSet.pair (g i).1.val (g i).2.val) ∈ W ∧
      Function.Surjective g) := by
  intro W
  have hw := (site h e.height).generic_extension h hg
  have dc := ((site h e.height).full_choice h hg.1 hw hc).dependentChoice hw
  obtain ⟨_,_,_,_,b,bb,_⟩ := realize_atlas d.model d.choice d.universe_mem d.hered
    d.labels_mem d.sub d.charge d.valid d.full
  have sb := (mass_size e h hc hg m d.choice d.universe_mem d.hered d.sub
    (space d.model d.universe_mem d.labels_mem d.charge) rfl).1
  have sm : SmallSet W (masks N) := small_power e h hc hg m e.core.infinity
  have mw := m.sub hg d.labels_mem
  constructor
  · obtain ⟨f,mf,inB,onto⟩ := sb.listing hw dc mw bb
    refine ⟨fun i => ⟨f i,inB i⟩,mf,?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨i,e⟩ := onto x hx
    exact ⟨i,Subtype.ext e⟩
  obtain ⟨A,ma,eq⟩ := cross_mem hw (m.sub hg (masks_mem d.model)) mw
  have sa := sm.cross hw sb ma (fun z ea => (eq z).mp ea)
  have ne : ZFSet.pair ∅ b ∈ A := (eq _).mpr ⟨_,empty_mask d.model,b,bb,rfl⟩
  obtain ⟨f,mf,inA,onto⟩ := sa.listing hw dc ma ne
  choose x mx y my ef using fun i => (eq _).mp (inA i)
  refine ⟨fun i => (⟨x i,mx i⟩,⟨y i,my i⟩),?_,?_⟩
  · exact (congrArg (fun v => omegaGraph v ∈ W) (funext ef)).mpr mf
  rintro ⟨⟨a,aa⟩,⟨b,bb⟩⟩
  obtain ⟨i,ei⟩ := onto _ ((eq _).mpr ⟨_,aa,_,bb,rfl⟩)
  obtain ⟨ex,ey⟩ := ZFSet.pair_inj.mp ((ef i).trans ei)
  exact ⟨i,Prod.ext (Subtype.ext ex) (Subtype.ext ey)⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
