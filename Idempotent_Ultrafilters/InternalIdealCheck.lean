module

public import Idempotent_Ultrafilters.InternalIdealLayout

/-! # Definability of validity for six-field records -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set Binary

variable {M : Set V} {k : ℕ} {x : Env k → V} {a b : Env k → ℕ}

theorem labels_term (h : TransitiveZF M) (mx : Term M x) (ma : Number M a) :
    Number M fun v => labels (x v) (a v) :=
  ((mx.readAt (i := fun _ => 4) (Term.param (nat_mem_model h 4)) h).readAt ma h).num h

theorem triangle_term (h : TransitiveZF M) (mx : Term M x) (ma : Number M a)
    (mb : Number M b) : Number M fun v => triangle (x v) (a v) (b v) :=
  (((mx.readAt (i := fun _ => 5) (Term.param (nat_mem_model h 5)) h).readAt ma h).readAt mb h).num h

theorem support_term (h : TransitiveZF M) (mx : Term M x) :
    RealTerm M fun v => range (labels (x v)) := by
  apply realAbstraction h (fun v n => ∃ i, labels (x v) i = n)
  apply exNat h
  exact eqNat (labels_term h mx.weaken.weaken ((first M (k+1)).num h)) ((first M k).num h).lift

theorem source_term (h : TransitiveZF M) (mx : Term M x) :
    RealTerm M fun v => source (x v) :=
  (mx.readAt (i := fun _ => 3) (Term.param (nat_mem_model h 3)) h).toReal h

theorem reprint_term (h : TransitiveZF M) (mx : Term M x) :
    Term M fun v => reprint (x v) := by
  have i := (first M k).num h
  have j := (first M (k+1)).num h
  refine bundle_term h (support_term h mx) ?_ ?_ (source_term h mx) ?_ ?_
  · apply Term.graph_by h
    exact listed_term h mx.weaken i
  · apply realAbstraction h
    exact flag_test h mx.weaken i
  · apply Term.graph_by h
    exact labels_term h mx.weaken i
  · apply Term.graph_by h
    apply Term.graph_by h
    exact triangle_term h mx.weaken.weaken i.lift j

theorem derivation_def (h : TransitiveZF M) (mx : Term M x) {t : Env k → V} (mt : Term M t) :
    Definable M fun v => Derivation (triangle (x v)) (t v) := by
  unfold Derivation
  apply allNat h
  apply allNat h
  have i := ((first M k).num h).lift
  have n := (first M (k+1)).num h
  apply (mt.weaken.weaken.relation i n h).imp
  apply exNat h
  have j := (first M (k+2)).num h
  have e := triangle_term h mx.weaken.weaken.weaken i.lift j
  apply ((i.lift.mem j).congr fun _ _ => nat_mem).and
  apply (eqNat n.lift e).or
  apply exNat h
  apply exNat h
  have a := ((first M (k+3)).num h).lift
  have b := (first M (k+4)).num h
  exact ((j.lift.lift.mem a).congr fun _ _ => nat_mem).and
    ((mt.weaken.weaken.weaken.weaken.weaken.relation a b h).and
      (eqNat n.lift.lift.lift (plus h e.lift.lift b)))

theorem packet_def (h : TransitiveZF M) (mx : Term M x) (ma : Number M a) (mb : Number M b) :
    Definable M fun v => Packet M (triangle (x v)) (a v) (b v) := by
  unfold Packet
  apply Hierarchy.exValue
  have d := first M k
  exact (d.relation ma.lift mb.lift h).and (derivation_def h mx.weaken d)

theorem checked_def (h : TransitiveZF M) (mx : Term M x) :
    Definable M fun v => Checked M (x v) := by
  unfold Checked
  apply allNat h
  apply allNat h
  have i := ((first M k).num h).lift
  have t := (first M (k+1)).num h
  apply (packet_def h mx.weaken.weaken i t).imp
  apply allNat h
  have j := (first M (k+2)).num h
  have x := mx.weaken.weaken.weaken
  exact (Diagonal.le j i.lift).imp ((FilterTest.digit t.lift (listed_term h x j)).iff
    (flag_test h x j))

theorem clean_def (h : TransitiveZF M) (mx : Term M x) :
    Definable M fun v => Clean (x v) := by
  have i := (first M k).num h
  have j := (first M (k+1)).num h
  have z : Number M (fun _ : Env (k+1) => 0) := Term.param (nat_mem_model h _)
  unfold Clean
  apply Definable.and
  · apply allNat h
    exact (FilterTest.digit z (listed_term h mx.weaken i)).neg
  · apply allNat h
    apply allNat h
    exact (eqNat (triangle_term h mx.weaken.weaken i.lift j) z.lift).neg

theorem closed_def (h : TransitiveZF M) (mx : Term M x) :
    Definable M fun v => Closed (x v) := by
  have i := (first M k).num h
  have j := (first M (k+1)).num h
  have n := (first M (k+2)).num h
  have u := listed_term h mx.weaken.weaken i.lift
  have w := listed_term h mx.weaken.weaken.weaken n
  unfold Closed
  apply Definable.and
  · apply allNat h
    apply exNat h
    have neg : RealTerm M (fun v : Env (k+2) => (listed (x (drop (drop v))) (num (drop v 0)))ᶜ) :=
      realAbstraction h (fun v m => m ∉ listed (x (drop (drop v))) (num (drop v 0)))
        (FilterTest.digit n u.weaken).neg
    exact mask_test h (listed_term h mx.weaken.weaken j) neg
  apply Definable.and
  · apply allNat h
    apply allNat h
    apply (eqNat j (b := fun _ => 0) (Term.param (nat_mem_model h _))).neg.imp
    apply exNat h
    exact mask_test h w (block_term h u.weaken j.lift)
  · apply allNat h
    apply allNat h
    apply exNat h
    exact mask_test h w (interReal h u.weaken (listed_term h mx.weaken.weaken j).weaken)

theorem positioned_def (h : TransitiveZF M) (mx : Term M x) :
    Definable M fun v => Positioned (x v) := by
  have i := (first M k).num h
  have j := (first M (k+1)).num h
  have a := labels_term h mx.weaken i
  have b := labels_term h mx.weaken.weaken j
  have t := triangle_term h mx.weaken.weaken i.lift j
  unfold Positioned
  apply Definable.and
  · apply allNat h
    exact FilterTest.digit a (source_term h mx.weaken)
  · apply allNat h
    apply allNat h
    exact ((i.lift.mem j).congr fun _ _ => nat_mem).imp (((a.lift.mem b).congr
      fun _ _ => nat_mem).and ((eqNat (low_number h t) a.lift).and
        (eqNat (high_number h t) b)))

theorem valid_def (h : TransitiveZF M) (mx : Term M x) :
    Definable M fun v => Valid M (x v) :=
  (mx.eq (reprint_term h mx)).and ((clean_def h mx).and ((closed_def h mx).and
    ((positioned_def h mx).and (checked_def h mx))))

end Idempotent_Ultrafilters.Universe.Arrays
