module

public import Idempotent_Ultrafilters.MassBoundSearch

/-! # Absoluteness of window feasibility tests from two internal sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set

open Demand Track

variable {M : Set V} {P U : V}

theorem fits_def (h : TransitiveZF M) {l} {X : Env l → Set ℕ} {r g b : Env l → V}
    {k n : Env l → ℕ} (hx : RealTerm M X) (hr : Term M r) (hg : Term M g)
    (hb : Term M b) (hk : Number M k) (hn : Number M n) :
    Definable M fun v => Fits (X v) (readAt (r v)) (g v) (b v) (k v) (n v) := by
  have p := ((hb.leftPart h).rightPart h).rightPart h
  have startCode := (p.rightPart h).num h
  have bound := (hb.rightPart h).num h
  apply ((startCode.eq hk).congr fun _ _ => nat_inj.eq_iff).and
  apply ((bound.eq hn).congr fun _ _ => nat_inj.eq_iff).and
  apply Definable.and
  · unfold Covers
    apply allNat h
    have j := (first M l).num h
    have z := (hr.weaken.readAt j h).leftPart h
    have f := (((hb.leftPart h).rightPart h).leftPart h).weaken
    exact ((j.mem hk.lift).congr fun _ _ => nat_mem).imp
      ((((Term.param h.empty).pair z h).mem f).and ((hg.weaken.pair z h).mem f))
  apply allNat h
  have m := (first M l).num h
  exact (Diagonal.le m hn.lift).imp ((Term.mem m (p.leftPart h).weaken).iff
    (FilterTest.digit m hx.weaken))

theorem request_def (h : TransitiveZF M) (mu : U ∈ M) (mp : P ∈ M)
    {d} {X : Env d → Set ℕ} {r : Env d → V} {l a : Env d → ℕ}
    (hx : RealTerm M X) (hr : Term M r) (hl : Number M l) (ha : Number M a) :
    Definable M fun v => Request U P (l v) (X v) (readAt (r v)) (entry (a v)) := by
  unfold Request
  apply Tower.bex h (Term.param mu)
  have g := first M d
  have i := (first M (d+1)).num h
  have lt := (i.mem hl.lift.lift).congr fun _ _ => nat_mem
  apply Definable.and
  · apply allNat h
    exact lt.imp ((Term.mem i g.weaken).iff
      (((hr.weaken.weaken.readAt i h).rightPart h).eq (Term.param (nat_mem_model h 1))))
  apply allNat h
  apply lt.imp
  apply Tower.bex h (Term.param mp)
  exact fits_def h hx.weaken.weaken.weaken hr.weaken.weaken.weaken g.weaken.weaken
    (first M (d+2)) i.lift (entry_def h ha.lift.lift.lift i.lift)

theorem check_coded (h : TransitiveZF M) (mu : U ∈ M) (mp : P ∈ M) :
    Query.Coded M (check U P) := by
  intro d a X r ha hx hr
  unfold check
  apply allNat h
  have l := (first M d).num h
  have n := size_def h ha
  apply ((l.mem n.lift).congr fun _ _ => nat_mem).imp
  refine Definable.imp ?_ (request_def h mu mp hx.weaken hr.weaken l ha.lift)
  apply allNat h
  have k := (first M (d+1)).num h
  exact ((k.mem l.lift).congr fun _ _ => nat_mem).imp
    (((entry_def h ha.lift.lift k).mem n.lift.lift).congr fun _ _ => nat_mem)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
