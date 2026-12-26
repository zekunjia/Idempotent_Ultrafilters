module

public import Idempotent_Ultrafilters.CollapseMenuBound
public import Idempotent_Ultrafilters.SampleCardSolve
public import Idempotent_Ultrafilters.SampleCardAlign
public import Idempotent_Ultrafilters.SampleCardSupply
public import Idempotent_Ultrafilters.SampleCardFull
public import Idempotent_Ultrafilters.SampleMenuReading

/-! # Local exclusion from coupled generic filters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

open Sample Sample.Card
open scoped Classical

variable {e : InaccessibleCut M D K} {h : TransitiveZF M}

theorem Intermediate.twin_bound (m : Intermediate e h G N)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (cn : InternalChoice N) {J : Mixed.Family} (hj : EndpointIdeal ((site h e.height).ext G) J)
    {x : V} (mx : x ∈ N) (φ : Formula 2)
    (he : ∀ z ∈ (site h e.height).ext G,
      z ∈ family J ↔ φ.sat ((site h e.height).ext G) (args x z))
    {w : Mixed.Family} {R : Set ℕ} (r : BranchReflection N w R)
    (mr : R ∈ reals ((site h e.height).ext G)) (ri : R.Infinite)
    {I : Type} [Preorder I] [Nonempty I] {S : Site N I} {C : V} (mc : C ∈ D)
    (small : S.carrier ⊆ C) (ccc : ∀ A, S.MaximalFamily A → SmallSet N (S.labels A))
    (t : SampleNames S) (complete : t.Complete)
    (st : SmallSet ((site h e.height).ext G) t.labels)
    {z : V} (mz : z ∈ t.labels) (tw : Twins t z w) : False := by
  have mo := models e h hc hg
  have sub := m.sub hg
  have zn := m.zf.transitive t.labels_mem mz
  obtain ⟨L,ml,sign⟩ := m.sound_menu hm hc hg mc small hj mx φ he t complete mz
  obtain ⟨U,mu,good,sup⟩ := supply m.zf cn ccc t zn ml
  obtain ⟨T,ht,rep⟩ := table m.zf t zn ml mu
  obtain ⟨d,ix,_,_⟩ := m.board_exists hc hg S mc small t mz ml st
  obtain ⟨s,ms,hs,align,full⟩ := Card.full m.zf mo.outer (mo.choice.dependentChoice mo.outer)
    sub mu sup d ix
  refine menu_bound e h hm hc hg hj r m.zf (m.base e.height) sub mr ri mu
    (alignment_def m.zf) alignment_local ht ?_ ms hs
    (fun X _ _ _ => (alignment_iff X s).mpr align) ?_
  · intro Y hy t' _ inU q A ma
    exact tw.solve m.zf zn ml mu (fun i => good _ (inU i)) inU rep
      ((alignment_iff Y t').mp q) hy ma
  · intro W d' f mf vf Y my yi tail
    have ok := fun i => good _ (hs i)
    obtain ⟨H,hg',mh,hit⟩ := generic_of_valid m.zf t ok hs rep full mo.outer sub ms mf vf
    have read := Card.reads m.zf zn ml ok hs rep align hg' hit
    rw [read.mask]
    apply sign H hg' mh (fun i => label (s i)) (fun i => (ok i).1) full.labels _
      (read.bit.symm.trans (by simp [d'])) Y my yi
    intro j
    obtain ⟨n,hn⟩ := tail j
    exact ⟨n,fun k le hy => (read.row j k).mp (hn k le hy)⟩

end Idempotent_Ultrafilters.Universe.Collapse
