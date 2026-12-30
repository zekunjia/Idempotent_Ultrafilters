module

public import Idempotent_Ultrafilters.FefermanName

/-!
# A ground name for the finite-stage real domain

The single name is built before evaluation at a generic. In particular
its invariance does not rely on choosing arbitrary, unrelated names for
the same set in different presentations.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V} {G H J : Set (P rows)} {a b u x C T : V} {h : TransitiveZF M}

private def keep (h : TransitiveZF M) (a t z : V) :=
  (∀ e ∈ leftPart z, leftPart (leftPart e) ∈ a) ∧
    ∃ i ∈ ZFSet.omega, rightPart z = (cohen h).standard i ∧ ZFSet.pair (leftPart z) i ∈ t

private noncomputable def render (h : TransitiveZF M) (C a t : V) :=
  ZFSet.sep (keep h a t) ((cohen h).table C)

private theorem renderTerm (h : TransitiveZF M) (mc : C ∈ M) {k : ℕ} {s t : Env k → V}
    (hs : Term M s) (ht : Term M t) :
    Term M fun v => render h C (s v) (t v) := by
  apply (Term.param ((cohen h).table_mem h mc)).comprehend h
    (fun v z => keep h (s v) (t v) z)
  have z := first M k
  apply Definable.and
  · apply Tower.ball h (z.leftPart h)
    exact (((first M (k+1)).leftPart h).leftPart h).mem hs.weaken.weaken
  · apply Tower.bex h (Term.param h.infinity)
    have i := first M (k+1)
    exact ((z.rightPart h).weaken.eq ((cohen h).standard_term h i)).and
      (ht.weaken.weaken.relation (z.leftPart h).weaken i h)

private theorem render_mem (h : TransitiveZF M) (hg : G.Nonempty)
    (ec : ∀ i ∈ ZFSet.omega, (cohen h).standard i ∈ C) (a t i : V) :
    i ∈ (cohen h).value G (render h C a t) ↔ Collapse.Reads a t G i := by
  let S := cohen h
  have row (p) : (∀ e ∈ S.code p, leftPart (leftPart e) ∈ a) ↔
      ∀ e ∈ S.code p, Row a e := by
    constructor
    · intro e z hz
      obtain ⟨X,_,j,mj,y,my,rfl⟩ := (Collapse.decode rows p).row z hz
      exact ⟨X,by simpa only [leftPart_pair] using e _ hz,j,mj,y,my,rfl⟩
    · intro e z hz
      obtain ⟨X,mx,j,_,y,_,rfl⟩ := e z hz
      simpa only [leftPart_pair] using mx
  rw [S.mem_value]
  constructor
  · rintro ⟨p,hp,w,mw,rfl⟩
    have e := (ZFSet.mem_sep.mp mw).2
    simp only [keep,leftPart_pair,rightPart_pair] at e
    obtain ⟨ra,j,mj,rfl,r⟩ := e
    rw [S.standard_value hg]
    exact ⟨p,hp,(row _).mp ra,mj,r⟩
  · rintro ⟨p,hp,ra,mi,r⟩
    refine ⟨p,hp,_,ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨S.point p,ec _ mi⟩,?_⟩,
      S.standard_value hg i⟩
    simp only [keep,leftPart_pair,rightPart_pair]
    exact ⟨(row _).mpr ra,i,mi,rfl,r⟩

/-- A bounded family of names for the reals of every finite stage. -/
theorem library (h : TransitiveZF M) :
    ∃ D ∈ M, ∀ G, (cohen h).GroundGeneric G →
      (cohen h).value G ((cohen h).table D) = seed h G ∧
      ∀ x ∈ seed h G, LocalName h G G x := by
  let S := cohen h
  obtain ⟨C,mc,ec⟩ := (S.standard_term h (first M 0)).image h h.infinity
  have allc : ∀ i ∈ ZFSet.omega, S.standard i ∈ C := fun i hi => (ec _).mpr ⟨i,hi,rfl⟩
  obtain ⟨T,mt,ht⟩ := tables h S.inside
  have pow := internalPower_mem h (rows_mem h)
  obtain ⟨U,mu,eu⟩ := (finiteV_def h (first M 0)).separate h pow
  obtain ⟨Z,mz,ez⟩ := cross_mem h mu mt
  obtain ⟨D,md,ed⟩ := (renderTerm h mc ((first M 0).leftPart h) ((first M 0).rightPart h)).image h mz
  have law (z) : z ∈ D ↔ ∃ a, block a ∧ ∃ t ∈ T, render h C a t = z := by
    rw [ed]
    constructor
    · rintro ⟨w,mw,rfl⟩
      obtain ⟨a,ma,t,m,rfl⟩ := (ez _).mp mw
      obtain ⟨pa,fa⟩ := (eu _).mp ma
      exact ⟨a,⟨fa,(mem_internalPower.mp pa).2⟩,t,m,by simp⟩
    · rintro ⟨a,ha,t,m,rfl⟩
      have ma := stage_mem h ha.1 ha.2
      have mem := (eu a).mpr ⟨mem_internalPower.mpr ⟨ma,ha.2⟩,ha.1⟩
      exact ⟨_,(ez _).mpr ⟨a,mem,t,m,rfl⟩,by simp⟩
  have eval (G) (hg : S.GroundGeneric G) (a t x : V) (sx : x ⊆ ZFSet.omega) :
      S.value G (render h C a t) = x ↔ ∀ i ∈ ZFSet.omega, i ∈ x ↔
        ∃ p ∈ S.labels G, (∀ z ∈ p, Row a z) ∧ ZFSet.pair p i ∈ t := by
    have rule (i : V) (hi : i ∈ ZFSet.omega) :
        i ∈ S.value G (render h C a t) ↔
          ∃ p ∈ S.labels G, (∀ z ∈ p, Row a z) ∧ ZFSet.pair p i ∈ t := by
      rw [render_mem h hg.1.inhabited allc]
      constructor
      · rintro ⟨p,hp,e,_,r⟩
        exact ⟨_,ZFSet.mem_range.mpr ⟨⟨p,hp⟩,rfl⟩,e,r⟩
      · rintro ⟨p,hp,e,r⟩
        obtain ⟨⟨q,hq⟩,rfl⟩ := ZFSet.mem_range.mp hp
        exact ⟨q,hq,e,hi,r⟩
    constructor
    · rintro rfl
      exact rule
    · intro e
      apply ZFSet.ext
      intro i
      by_cases hi : i ∈ ZFSet.omega
      · exact (rule i hi).trans (e i hi).symm
      · rw [render_mem h hg.1.inhabited allc]
        exact iff_of_false (fun ⟨_,_,_,m,_⟩ => hi m) (fun m => hi (sx m))
  have fixed (G) (a t : V) : Fixed h G a (render h C a t) := by
    intro H J j k eq
    apply ZFSet.ext
    intro i
    rw [render_mem h j.generic.1.inhabited allc,render_mem h k.generic.1.inhabited allc,
      ← trace_read,eq,trace_read]
  refine ⟨D,md,fun G hg => ?_⟩
  have forward (x : V) (hx : x ∈ seed h G) :
      ∃ a, block a ∧ ∃ u ∈ D, Fixed h G a u ∧ S.value G u = x := by
    obtain ⟨sx,a,fa,sa,mx⟩ := (mem_seed h).mp hx
    obtain ⟨t,ht',read⟩ := (atStage_iff h (rows_mem h) hg ht (stage_mem h fa sa) sa sx).mpr mx
    exact ⟨a,⟨fa,sa⟩,_,(law _).mpr ⟨a,⟨fa,sa⟩,t,ht',rfl⟩,fixed G a t,
      (eval G hg a t x sx).mpr read⟩
  constructor
  · apply ZFSet.ext
    intro x
    rw [S.mem_table_value hg.1.inhabited]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨a,ha,t,mt',rfl⟩ := (law _).mp hu
      have sx : S.value G (render h C a t) ⊆ ZFSet.omega := by
        intro i hi
        obtain ⟨_,_,_,mi,_⟩ := (render_mem h hg.1.inhabited allc a t i).mp hi
        exact mi
      exact (mem_seed h).mpr ⟨sx,a,ha.1,ha.2,
        (atStage_iff h (rows_mem h) hg ht (stage_mem h ha.1 ha.2) ha.2 sx).mp
          ⟨t,mt',(eval G hg a t _ sx).mp rfl⟩⟩
    · intro hx
      obtain ⟨_,_,u,hu,_,e⟩ := forward x hx
      exact ⟨u,hu,e⟩
  · intro x hx
    obtain ⟨a,ha,u,hu,f,e⟩ := forward x hx
    exact ⟨a,ha,u,h.transitive md hu,f,e⟩

theorem seed_name (v : View h G H) : LocalName h G H (seed h G) := by
  obtain ⟨D,md,e⟩ := library h
  refine ⟨∅,⟨FiniteV.empty,by simp⟩,_,(cohen h).table_mem h md,?_,(e _ v.generic).1.trans v.domain⟩
  intro I K i k _
  rw [(e _ i.generic).1,(e _ k.generic).1,i.domain,k.domain]

theorem element_name (v : View h G H) (mx : x ∈ seed h G) : LocalName h G H x := by
  obtain ⟨_,_,e⟩ := library h
  obtain ⟨a,ha,u,mu,f,eq⟩ := (e _ v.generic).2 x (v.domain.symm ▸ mx)
  refine ⟨a,ha,u,mu,?_,eq⟩
  intro I K i k same
  exact f ⟨i.generic,i.outer.trans v.outer.symm,i.domain.trans v.domain.symm⟩
    ⟨k.generic,k.outer.trans v.outer.symm,k.domain.trans v.domain.symm⟩ same

end Idempotent_Ultrafilters.Universe.Feferman
