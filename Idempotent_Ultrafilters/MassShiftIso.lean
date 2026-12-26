module

public import Idempotent_Ultrafilters.MassShift
public import Idempotent_Ultrafilters.MassJoinTruth
public import Idempotent_Ultrafilters.RawIsomorphism

/-! # Transporting generic event readings by involutive shifts -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName

variable {M : Set V} {d : Space M}

theorem code_event (d : Space M) (p : d.P) : d.Event (d.site.code p) :=
  ⟨(d.unpack p).mem,(d.unpack p).stream⟩

namespace Shift

variable (u : d.Shift)

theorem positive_image (p : d.P) : ∃ q : d.P, d.site.code q = u.act (d.site.code p) := by
  have a := u.event (d.code_event p)
  apply d.of_stream a.1 a.2
  rw [u.vol (d.code_event p)]
  exact (d.unpack p).pos

noncomputable def send (p : d.P) : d.P := (u.positive_image p).choose

theorem send_code (p : d.P) : d.site.code (u.send p) = u.act (d.site.code p) :=
  (u.positive_image p).choose_spec

theorem involutive : Function.Involutive u.send := by
  intro p
  apply d.site.inj
  rw [u.send_code,u.send_code,u.twice (d.code_event p)]

/-- The shift acts on codes, so it induces an order automorphism even
before quotienting the event streams by vanishing distance. -/
noncomputable def iso : d.P ≃o d.P where
  toFun := u.send
  invFun := u.send
  left_inv := u.involutive
  right_inv := u.involutive
  map_rel_iff' := by
    intro p q
    change Below d.w (d.site.code (u.send p)) (d.site.code (u.send q)) ↔
      Below d.w (d.site.code p) (d.site.code q)
    rw [u.send_code,u.send_code,u.order (d.code_event p) (d.code_event q)]

@[simp] theorem iso_code (p : d.P) : d.site.code (u.iso p) = u.act (d.site.code p) :=
  u.send_code p

theorem ground_iso : d.site.GroundIso d.site u.iso := by
  intro k x y hx hy
  apply ((hx.mem (Term.param d.site.inside)).and ((u.internal hx).eq hy)).congr
  intro v _
  constructor
  · rintro ⟨e,eq⟩
    obtain ⟨p,ep⟩ := (d.site.elements _).mp e
    exact ⟨p,ep,by rw [u.iso_code,ep,eq]⟩
  · rintro ⟨p,ep,eq⟩
    exact ⟨(d.site.elements _).mpr ⟨p,ep⟩,by rw [← ep,← u.iso_code,eq]⟩

theorem generic {H : Set d.P} (hg : d.site.GroundGeneric H) : d.site.GroundGeneric (u.iso '' H) :=
  d.site.map_generic d.site d.model u.iso u.ground_iso hg

theorem hit {H : Set d.P} {s : V} (hs : d.Event s) :
    d.Hit (u.iso '' H) s ↔ d.Hit H (u.act s) := by
  have e (p : d.P) : Below d.w (d.site.code (u.iso p)) s ↔
      Below d.w (d.site.code p) (u.act s) := by
    rw [u.iso_code,← u.order (d.code_event p) (u.event hs),u.twice hs]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,le⟩
    exact ⟨p,hp,(e p).mp le⟩
  · rintro ⟨p,hp,le⟩
    exact ⟨u.iso p,Set.mem_image_of_mem u.iso hp,(e p).mpr le⟩

end Shift

end Idempotent_Ultrafilters.Universe.Mass.Space
