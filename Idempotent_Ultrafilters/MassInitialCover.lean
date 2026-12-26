module

public import Idempotent_Ultrafilters.MassContinuity

/-! # Finite coverage by a coded predense sequence -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName Filter
open scoped Topology

variable {M : Set V} (d : Space M) {t : V}

/-- The complement of a proper upper bound would itself be a
condition incompatible with every member of the list. -/
theorem full_of_cover {s : V} (hs : d.Event s)
    (p : ℕ → d.P) (cover : ∀ q, ∃ i, Site.Together q (p i))
    (upper : ∀ i, Below d.w (d.site.code (p i)) s) : volume d.w s = 1 := by
  apply le_antisymm (hs.2.bounds d.model d.alg d.charge).2
  have top := constant_stream d.model d.alg d.charge d.alg.univ
  rw [← d.charge.total,← volume_constant d.w d.X]
  apply Below.mono _ d.model d.alg d.charge top hs.2
  apply (below_iff d.model d.alg d.charge top hs.2).mpr
  have c := d.compl_event hs
  rw [c.2.mass_eq]
  intro pos
  obtain ⟨q,eq⟩ := d.of_stream c.1 c.2 pos
  obtain ⟨i,together⟩ := cover q
  apply (d.below_compl_iff (p i) q).mp _ (by
    obtain ⟨r,rq,rp⟩ := together
    exact ⟨r,rp,rq⟩)
  rw [eq]
  refine (upper i).trans ?_ d.model d.alg d.charge (d.unpack (p i)).stream hs.2
    (d.compl_event c).2
  apply Below.of_subset d.model d.charge
  intro j z hz
  simp only [readAt_diff,readAt_constant,ZFSet.mem_sdiff]
  exact ⟨d.alg.sub _ (hs.2.2.1 j) hz,fun f => f.2 hz⟩

theorem tendsto_initial (hc : DependentChoice M) (mt : t ∈ M)
    (p : ℕ → d.P) (ep : ∀ i, d.site.code (p i) = readAt t i)
    (cover : ∀ q, ∃ i, Site.Together q (p i)) :
    Tendsto (fun n => volume d.w (initial d.X t n)) atTop (𝓝 1) := by
  have ev (i) : d.Event (readAt t i) := by
    rw [← ep i]
    exact ⟨(d.unpack (p i)).mem,(d.unpack (p i)).stream⟩
  have seq : omegaGraph (initial d.X t) ∈ M :=
    omegaGraph_of_term d.model
      (initial_term d.model (Term.param d.alg.space) (Term.param mt) ((first M 0).num d.model))
  obtain ⟨s,hs,upper,cv⟩ := continuous_join hc seq (d.initial_event ev)
    (fun _ _ h => initial_mono h)
  have eq : volume d.w s = 1 := by
    apply d.full_of_cover hs p cover
    intro i
    rw [ep i]
    exact (Below.join_right d.model d.charge _ _).trans
      (by simpa only [d.initial_succ ev i] using upper (i+1))
      d.model d.alg d.charge (ev i).2 ((d.initial_event ev i).join (ev i)).2 hs.2
  rwa [eq] at cv

theorem finite_coverage (hc : DependentChoice M) (mt : t ∈ M)
    (p : ℕ → d.P) (ep : ∀ i, d.site.code (p i) = readAt t i)
    (cover : ∀ q, ∃ i, Site.Together q (p i)) {ε : ℝ} (pos : 0 < ε) :
    ∃ n, 1 - ε < volume d.w (initial d.X t n) :=
  ((d.tendsto_initial hc mt p ep cover).eventually
    (lt_mem_nhds (sub_lt_self _ pos))).exists

end Idempotent_Ultrafilters.Universe.Mass.Space
