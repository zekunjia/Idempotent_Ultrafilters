module

public import Idempotent_Ultrafilters.MassSite
public import Idempotent_Ultrafilters.MassLattice
public import Idempotent_Ultrafilters.SampleGenericAntichain

/-! # Compatibility of positive streams -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName

variable {M : Set V} (d : Space M)

/-- Package an internal positive stream as a condition in the small site. -/
theorem of_stream {s : V} (ms : s ∈ M) (a : Stream d.C d.w s) (pos : 0 < volume d.w s) :
    ∃ p : d.P, d.site.code p = s := by
  let r : d.Pos := ⟨s,ms,a,pos⟩
  exact ⟨d.unpack.symm r,congrArg Pos.val (d.unpack.apply_symm_apply r)⟩

/-- A common strengthening exists precisely when the pointwise meet
has positive limiting volume. -/
theorem together_iff (p q : d.P) :
    Site.Together p q ↔ 0 < volume d.w (meet (d.site.code p) (d.site.code q)) := by
  have a : Stream d.C d.w (d.site.code p) := (d.unpack p).stream
  have b : Stream d.C d.w (d.site.code q) := (d.unpack q).stream
  have c := a.meet b d.model d.alg d.charge
  constructor
  · rintro ⟨r,rp,rq⟩
    have f : Stream d.C d.w (d.site.code r) := (d.unpack r).stream
    have sub := Below.meet rp rq d.model d.alg d.charge f a b
    exact lt_of_lt_of_le (d.unpack r).pos (sub.mono d.model d.alg d.charge f c)
  · intro pos
    have m := (meet_term d.model (Term.param (d.unpack p).mem)
      (Term.param (d.unpack q).mem)).closed Fin.elim0 (fun i => Fin.elim0 i)
    obtain ⟨r,er⟩ := d.of_stream m c pos
    refine ⟨r,?_⟩
    change Below d.w (d.site.code r) (d.site.code p) ∧ Below d.w (d.site.code r) (d.site.code q)
    rw [er]
    exact ⟨Below.meet_left d.model d.charge _ _,Below.meet_right d.model d.charge _ _⟩

end Idempotent_Ultrafilters.Universe.Mass.Space
