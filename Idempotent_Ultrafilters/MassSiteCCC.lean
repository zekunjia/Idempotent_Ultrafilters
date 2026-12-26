module

public import Idempotent_Ultrafilters.MassCCC
public import Idempotent_Ultrafilters.MassCompatible
public import Idempotent_Ultrafilters.MassVolumeOps

/-! # Internal countability of maximal families of positive streams

A finite antichain has a join whose volume is the sum of its volumes.
The join stays incompatible with any condition incompatible with each
member. Finite additivity therefore gives the uniform bound needed for
the internally coded levels of positive mass.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName

variable {M : Set V} (d : Space M)

theorem volume_disjoint {p q : d.P} (apart : ¬ Site.Together p q) :
    volume d.w (meet (d.site.code p) (d.site.code q)) = 0 :=
  le_antisymm (not_lt.mp ((d.together_iff p q).not.mp apart))
    ((((d.unpack p).stream.meet (d.unpack q).stream d.model d.alg d.charge).bounds
      d.model d.alg d.charge).1)

private theorem join_avoids {p q t r : d.P}
    (eq : d.site.code t = join (d.site.code p) (d.site.code q))
    (rp : ¬ Site.Together r p) (rq : ¬ Site.Together r q) : ¬ Site.Together r t := by
  have c : Stream d.C d.w (d.site.code r) := (d.unpack r).stream
  have a := c.meet (d.unpack p).stream d.model d.alg d.charge
  have b := c.meet (d.unpack q).stream d.model d.alg d.charge
  have u := a.meet b d.model d.alg d.charge
  have v := c.meet ((d.unpack p).stream.join (d.unpack q).stream d.model d.alg d.charge)
    d.model d.alg d.charge
  have incl := a.inclusion_exclusion b d.model d.alg d.charge u v (readAt_meet _ _)
    (fun i => by
      ext z
      simp only [readAt_meet,readAt_join,ZFSet.mem_inter,ZFSet.mem_union,and_or_left])
  have le := le_add_of_nonneg_right (a := volume d.w
    (meet (d.site.code r) (join (d.site.code p) (d.site.code q))))
    (u.bounds d.model d.alg d.charge).1
  rw [d.together_iff,eq,not_lt]
  exact le.trans (incl.trans ((congrArg₂ (· + ·) (d.volume_disjoint rp)
    (d.volume_disjoint rq)).trans (zero_add _))).le

/-- A nonempty finite antichain can be merged without changing its total
weight or acquiring any new compatible conditions. -/
theorem antichain_join {s : Finset d.P} (ne : s.Nonempty)
    (apart : (s : Set d.P).Pairwise (fun p q => ¬ Site.Together p q)) :
    ∃ t : d.P, volume d.w (d.site.code t) = ∑ p ∈ s, volume d.w (d.site.code p) ∧
      ∀ r : d.P, (∀ p ∈ s, ¬ Site.Together r p) → ¬ Site.Together r t := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton p => exact ⟨p,(Finset.sum_singleton _ _).symm,fun _ h => h p (by simp)⟩
  | cons p s hp _ ih =>
    have sub : (s : Set d.P) ⊆ ↑(Finset.cons p s hp) := fun _ e => Finset.mem_cons.mpr (Or.inr e)
    have mem : p ∈ Finset.cons p s hp := Finset.mem_cons.mpr (Or.inl rfl)
    obtain ⟨q,eq,avoid⟩ := ih (apart.mono sub)
    have pq : ¬ Site.Together p q := avoid p fun r hr =>
      apart mem (sub hr) (fun e => hp (e.symm ▸ hr))
    have a : Stream d.C d.w (d.site.code p) := (d.unpack p).stream
    have b : Stream d.C d.w (d.site.code q) := (d.unpack q).stream
    have v := a.join b d.model d.alg d.charge
    have add := a.inclusion_exclusion b d.model d.alg d.charge
      (a.meet b d.model d.alg d.charge) v (readAt_meet _ _) (readAt_join _ _)
    rw [d.volume_disjoint pq,add_zero] at add
    have pos : 0 < volume d.w (join (d.site.code p) (d.site.code q)) :=
      add.symm ▸ add_pos (d.unpack p).pos (d.unpack q).pos
    have m : join (d.site.code p) (d.site.code q) ∈ M :=
      (join_term d.model (Term.param (d.unpack p).mem)
      (Term.param (d.unpack q).mem)).closed Fin.elim0 (fun i => Fin.elim0 i)
    obtain ⟨t,et⟩ := d.of_stream m v pos
    refine ⟨t,?_,fun r e => d.join_avoids et (e p mem) (avoid r fun j hj => e j (sub hj))⟩
    rw [et,add,eq,Finset.sum_cons]

theorem antichain_bound (s : Finset d.P)
    (apart : (s : Set d.P).Pairwise (fun p q => ¬ Site.Together p q)) :
    ∑ p ∈ s, volume d.w (d.site.code p) ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨t,eq,_⟩ := d.antichain_join ne apart
  rw [← eq]
  exact ((d.unpack t).stream.bounds d.model d.alg d.charge).2

theorem ccc (hc : InternalChoice M) :
    ∀ A, d.site.MaximalFamily A → SmallSet M (d.site.labels A) := by
  apply d.site.ccc_of_mass d.model hc (mass_internal d.model d.alg d.charge)
  · intro p
    exact ((d.unpack p).stream.mass_eq).symm ▸ (d.unpack p).pos
  · intro s apart
    have e (p : d.P) : mass d.C d.w (d.site.code p) = volume d.w (d.site.code p) :=
      (d.unpack p).stream.mass_eq
    simp only [e]
    exact d.antichain_bound s apart

end Idempotent_Ultrafilters.Universe.Mass.Space
