module

public import Idempotent_Ultrafilters.MassHull
public import Idempotent_Ultrafilters.MassCompatible
public import Idempotent_Ultrafilters.SampleFacts

/-! # Truth of internally coded suprema of positive events -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName

variable {M : Set V} (d : Space M)

/-- A stream need not have positive volume to be tested against a filter. -/
def Hit (H : Set d.P) (s : V) := ∃ p ∈ H, Below d.w (d.site.code p) s

theorem compl_event {s : V} (hs : d.Event s) :
    d.Event (diff (constant d.X) s) :=
  ⟨(diff_term d.model (Term.param (constant_mem d.model d.alg.space))
    (Term.param hs.1)).closed Fin.elim0 (fun i => Fin.elim0 i),
    (constant_stream d.model d.alg d.charge d.alg.univ).diff hs.2 d.model d.alg d.charge⟩

theorem below_compl_iff (p q : d.P) :
    Below d.w (d.site.code p) (diff (constant d.X) (d.site.code q)) ↔
      ¬ Site.Together p q := by
  have a : Stream d.C d.w (d.site.code p) := (d.unpack p).stream
  have b : Stream d.C d.w (d.site.code q) := (d.unpack q).stream
  have c := d.compl_event (s := d.site.code q) ⟨(d.unpack q).mem,b⟩
  have e : diff (d.site.code p) (diff (constant d.X) (d.site.code q)) =
      meet (d.site.code p) (d.site.code q) := by
    apply congrArg omegaGraph
    funext i
    ext z
    simp only [readAt_diff,readAt_constant,ZFSet.mem_sdiff,ZFSet.mem_inter]
    have sub : z ∈ readAt (d.site.code p) i → z ∈ d.X :=
      fun hz => d.alg.sub _ (a.2.1 i) hz
    tauto
  rw [below_iff d.model d.alg d.charge a c.2,e,
    (a.meet b d.model d.alg d.charge).mass_eq,d.together_iff]

/-- A generic filter hits a least upper bound precisely by hitting the
ground family. This also covers the empty family and a null supremum. -/
theorem hit_least {A s : V} (ha : A ∈ M) (sub : A ⊆ d.site.carrier)
    (hs : d.Least A s) {H : Set d.P} (hg : d.site.GroundGeneric H) :
    d.Hit H s ↔ ∃ p ∈ H, d.site.code p ∈ A := by
  constructor
  · rintro ⟨p,hp,ps⟩
    by_contra no
    obtain ⟨q,hq,reject⟩ := (hg.says_iff d.model ha false).mpr (by simp [no])
    have c := d.compl_event (s := d.site.code q) ⟨(d.unpack q).mem,(d.unpack q).stream⟩
    have upper : d.Upper A (diff (constant d.X) (d.site.code q)) := by
      intro t ht
      obtain ⟨u,rfl⟩ := (d.site.elements _).mp (sub ht)
      apply (d.below_compl_iff u q).mpr
      rintro ⟨r,ru,rq⟩
      exact reject r rq ((d.site.code_down A r).mpr ⟨u,ru,ht⟩)
    have pc := ps.trans (hs.2.2 _ c upper) d.model d.alg d.charge
      (d.unpack p).stream hs.1.2 c.2
    obtain ⟨r,_,rp,rq⟩ := hg.1.common hp hq
    exact (d.below_compl_iff p q).mp pc ⟨r,rp,rq⟩
  · rintro ⟨p,hp,m⟩
    exact ⟨p,hp,hs.2.1 _ m⟩

end Idempotent_Ultrafilters.Universe.Mass.Space
