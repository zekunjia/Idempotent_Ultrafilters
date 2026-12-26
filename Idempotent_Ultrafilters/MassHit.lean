module

public import Idempotent_Ultrafilters.MassJoinTruth
public import Idempotent_Ultrafilters.MassVolumeOps
public import Idempotent_Ultrafilters.RawGeneric

/-! # Interpreting Boolean event operations along generic filters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName

variable {M : Set V} {d : Space M} {H : Set d.P} {s t : V}

theorem Event.meet (hs : d.Event s) (ht : d.Event t) : d.Event (Mass.meet s t) :=
  ⟨(meet_term d.model (Term.param hs.1) (Term.param ht.1)).closed Fin.elim0
    (fun i => Fin.elim0 i),hs.2.meet ht.2 d.model d.alg d.charge⟩

theorem Event.diff (hs : d.Event s) (ht : d.Event t) : d.Event (Mass.diff s t) :=
  ⟨(diff_term d.model (Term.param hs.1) (Term.param ht.1)).closed Fin.elim0
    (fun i => Fin.elim0 i),hs.2.diff ht.2 d.model d.alg d.charge⟩

theorem Hit.pos (hit : d.Hit H s) (hs : d.Event s) : 0 < volume d.w s := by
  obtain ⟨p,_,ps⟩ := hit
  exact lt_of_lt_of_le (d.unpack p).pos
    (ps.mono d.model d.alg d.charge (d.unpack p).stream hs.2)

theorem Hit.mono (hit : d.Hit H s) (hs : d.Event s) (ht : d.Event t)
    (st : Below d.w s t) : d.Hit H t := by
  obtain ⟨p,hp,ps⟩ := hit
  exact ⟨p,hp,ps.trans st d.model d.alg d.charge (d.unpack p).stream hs.2 ht.2⟩

variable (d) {H : Set d.P}

theorem hit_code (hg : d.site.GroundGeneric H) (p : d.P) :
    d.Hit H (d.site.code p) ↔ p ∈ H :=
  ⟨fun ⟨_,hq,qp⟩ => hg.1.upward hq qp,
    fun hp => ⟨p,hp,Below.refl d.model d.charge _⟩⟩

theorem exists_hit (hm : M.Countable) (hs : d.Event s) (pos : 0 < volume d.w s) :
    ∃ H, d.site.GroundGeneric H ∧ d.Hit H s := by
  obtain ⟨p,rfl⟩ := d.of_stream hs.1 hs.2 pos
  obtain ⟨H,hg,hp,_⟩ := d.site.generic_exists d.model hm p
  exact ⟨H,hg,(d.hit_code hg p).mpr hp⟩

theorem hit_meet (hg : d.site.GroundGeneric H) (hs : d.Event s) (ht : d.Event t) :
    d.Hit H (meet s t) ↔ d.Hit H s ∧ d.Hit H t := by
  constructor
  · intro hit
    exact ⟨hit.mono (hs.meet ht) hs (Below.meet_left d.model d.charge _ _),
      hit.mono (hs.meet ht) ht (Below.meet_right d.model d.charge _ _)⟩
  · rintro ⟨⟨p,hp,ps⟩,⟨q,hq,qt⟩⟩
    obtain ⟨r,hr,rp,rq⟩ := hg.1.common hp hq
    have rs := Below.trans rp ps d.model d.alg d.charge (d.unpack r).stream (d.unpack p).stream hs.2
    have rt := Below.trans rq qt d.model d.alg d.charge (d.unpack r).stream (d.unpack q).stream ht.2
    exact ⟨r,hr,rs.meet rt d.model d.alg d.charge (d.unpack r).stream hs.2 ht.2⟩

/-- Failure to hit an event forces a positive remainder below every
condition of the generic. The generic meets this definable requirement. -/
theorem hit_compl (hg : d.site.GroundGeneric H) (hs : d.Event s) :
    d.Hit H (diff (constant d.X) s) ↔ ¬ d.Hit H s := by
  have c := d.compl_event hs
  constructor
  · intro hc hit
    have pos := ((d.hit_meet hg hs c).mpr ⟨hit,hc⟩).pos (hs.meet c)
    have nul := (hs.meet c).2.volume_zero d.model d.alg d.charge (fun i => by
      ext z
      simp only [readAt_meet,readAt_diff,ZFSet.mem_inter,ZFSet.mem_sdiff,
        ZFSet.notMem_empty,iff_false]
      exact fun e => e.2.2 e.1)
    exact pos.ne nul.symm
  · intro no
    obtain ⟨q,hq,eq⟩ := d.site.hit_of_refinable d.model hg
      (F := fun y => d.site.refines y (diff (constant d.X) s))
      (d.site.test (first M 0) (Term.param c.1)) (by
        intro p hp
        have a : d.Event (d.site.code p) := ⟨(d.unpack p).mem,(d.unpack p).stream⟩
        have b := a.diff hs
        have pos : 0 < volume d.w (diff (d.site.code p) s) := by
          by_contra hn
          apply no
          refine ⟨p,hp,(below_iff d.model d.alg d.charge a.2 hs.2).mpr ?_⟩
          rwa [b.2.mass_eq]
        obtain ⟨r,er⟩ := d.of_stream b.1 b.2 pos
        change ∃ r : d.P, Below d.w (d.site.code r) (d.site.code p) ∧
          ¬ 0 < mass d.C d.w (diff (d.site.code r) (diff (constant d.X) s))
        refine ⟨r,?_⟩
        rw [er]
        refine ⟨Below.diff_left d.model d.charge _ _,
          (below_iff d.model d.alg d.charge b.2 c.2).mp ?_⟩
        apply Below.of_subset d.model d.charge
        intro i z hz
        simp only [readAt_diff,readAt_constant,ZFSet.mem_sdiff] at hz ⊢
        exact ⟨d.alg.sub _ (a.2.2.1 i) hz.1,hz.2⟩)
    exact ⟨q,hq,(below_iff d.model d.alg d.charge (d.unpack q).stream c.2).mpr eq⟩

theorem hit_diff (hg : d.site.GroundGeneric H) (hs : d.Event s) (ht : d.Event t) :
    d.Hit H (diff s t) ↔ d.Hit H s ∧ ¬ d.Hit H t := by
  have e : diff s t = meet s (diff (constant d.X) t) := by
    apply congrArg omegaGraph
    funext i
    ext z
    simp only [readAt_diff,readAt_constant,ZFSet.mem_inter,ZFSet.mem_sdiff]
    exact and_congr_right fun m => (and_iff_right (d.alg.sub _ (hs.2.2.1 i) m)).symm
  rw [e,d.hit_meet hg hs (d.compl_event ht),d.hit_compl hg ht]

theorem hit_join (hg : d.site.GroundGeneric H) (hs : d.Event s) (ht : d.Event t) :
    d.Hit H (join s t) ↔ d.Hit H s ∨ d.Hit H t := by
  constructor
  · intro hit
    by_cases e : d.Hit H s
    · exact Or.inl e
    have r := (d.hit_diff hg (hs.join ht) hs).mpr ⟨hit,e⟩
    refine Or.inr (r.mono ((hs.join ht).diff hs) ht (Below.of_subset d.model d.charge ?_))
    intro i z hz
    simp only [readAt_diff,readAt_join,ZFSet.mem_sdiff,ZFSet.mem_union] at hz
    exact hz.1.resolve_left hz.2
  · exact Or.rec (fun h => h.mono hs (hs.join ht) (Below.join_left d.model d.charge _ _))
      (fun h => h.mono ht (hs.join ht) (Below.join_right d.model d.charge _ _))

/-- For a countable ground model the generic interpretations also
reflect the order: every positive counterexample has a generic witness. -/
theorem below_iff_hits (hm : M.Countable) (hs : d.Event s) (ht : d.Event t) :
    Below d.w s t ↔ ∀ H, d.site.GroundGeneric H → d.Hit H s → d.Hit H t := by
  refine ⟨fun st _ _ hit => hit.mono hs ht st,fun e => ?_⟩
  rw [below_iff d.model d.alg d.charge hs.2 ht.2,(hs.diff ht).2.mass_eq]
  intro pos
  obtain ⟨H,hg,hit⟩ := d.exists_hit hm (hs.diff ht) pos
  obtain ⟨yes,no⟩ := (d.hit_diff hg hs ht).mp hit
  exact no (e H hg yes)

end Idempotent_Ultrafilters.Universe.Mass.Space
