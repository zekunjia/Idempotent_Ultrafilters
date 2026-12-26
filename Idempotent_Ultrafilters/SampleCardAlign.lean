module

public import Idempotent_Ultrafilters.SampleCard

/-! # Finite checks of address consistency for a sequence of requests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Card

open ForcingName

variable {M : Set V}

def alignment : Track.Rule := fun n _ s =>
  (∀ i < n, pos (s i) = i) ∧
  ∀ j < n, ∀ m < n, Bases.cell j m < n →
    name (s (Bases.cell j m)) = label (s j) ∧ col (s (Bases.cell j m)) = m

theorem alignment_local : Track.Local alignment := by
  intro n X Y s t _ e
  apply and_congr
  · exact forall_congr' fun i => forall_congr' fun hi => by rw [e i hi]
  · refine forall_congr' fun j => forall_congr' fun hj =>
      forall_congr' fun m => forall_congr' fun _ => forall_congr' fun hc => ?_
    rw [e j hj,e _ hc]

theorem alignment_def (h : TransitiveZF M) : Track.Internal M alignment := by
  intro k n X r hn _ hr
  apply Definable.and
  · apply allNat h
    have i := (first M k).num h
    apply ((i.mem hn.lift).congr fun _ _ => nat_mem).imp
    have a := (((hr.weaken.readAt i h).leftPart h).rightPart h).num h
    exact (a.eq i).congr fun _ _ => nat_inj.eq_iff
  · apply allNat h
    have j := (first M k).num h
    apply ((j.mem hn.lift).congr fun _ _ => nat_mem).imp
    apply allNat h
    have m := (first M (k+1)).num h
    have u := numbered h j.lift m
    apply ((m.mem hn.lift.lift).congr fun _ _ => nat_mem).imp
    apply ((u.mem hn.lift.lift).congr fun _ _ => nat_mem).imp
    have a := ((hr.weaken.weaken.readAt u h).rightPart h).leftPart h
    have b := ((hr.weaken.weaken.readAt j.lift h).leftPart h).leftPart h
    exact ((a.leftPart h).eq b).and ((((a.rightPart h).num h).eq m).congr fun _ _ =>
      nat_inj.eq_iff)

theorem alignment_iff (X : Set ℕ) (s : ℕ → V) : (∀ n, alignment n X s) ↔ Aligned s := by
  constructor
  · intro e
    refine ⟨fun i => (e (i+1)).1 i (Nat.lt_succ_self _),?_⟩
    intro j m
    exact (e (j + m + Bases.cell j m + 1)).2 j (by omega) m (by omega) (by omega)
  · exact fun a _ => ⟨fun i _ => a.1 i,fun j _ m _ _ => a.2 j m⟩

end Idempotent_Ultrafilters.Universe.Sample.Card
