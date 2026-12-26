module

public import Idempotent_Ultrafilters.SeedCodeData

/-! # Internal recognition of ordinal-tree codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {k : ℕ} {c w t y : Env k → V}

namespace SeedCode

theorem branch_def (h : TransitiveZF M) (hc : Term M c)
    (hw : Term M w) (ht : Term M t) (hy : Term M y) :
    Definable M fun v => Branch M (Lists (c v)) (w v) (t v) (y v) := by
  unfold Branch
  apply Hierarchy.exValue
  apply Hierarchy.exValue
  apply Hierarchy.exValue
  apply Hierarchy.exValue
  apply exReal h
  apply exReal h
  have p := (first M k).weaken.weaken.weaken.weaken.weaken
  have q := (first M (k+1)).weaken.weaken.weaken.weaken
  have a := (first M (k+2)).weaken.weaken.weaken
  have b := (first M (k+3)).weaken.weaken
  have A := ((first M (k+4)).toReal h).weaken
  have B := (first M (k+5)).toReal h
  have w' := hw.weaken.weaken.weaken.weaken.weaken.weaken
  have t' := ht.weaken.weaken.weaken.weaken.weaken.weaken
  have y' := hy.weaken.weaken.weaken.weaken.weaken.weaken
  have c' := hc.weaken.weaken.weaken.weaken.weaken.weaken
  have tag := (Term.param (nat_mem_model h 2)).pair (p.pair q h) h
  exact (w'.eq tag).and ((t'.eq (zip_term h A B)).and ((y'.eq (a.pair b h)).and
    (((record_term h p A a).mem c').and ((record_term h q B b).mem c'))))

theorem step_def (h : TransitiveZF M) (hc : Term M c)
    (hw : Term M w) (ht : Term M t) (hy : Term M y) :
    Definable M fun v => Step M (Lists (c v)) (w v) (t v) (y v) := by
  have tag := (Term.param (nat_mem_model h 0)).pair hy h
  have r := Term.param (ordered_mem h (nat_mem_model h 1) (nat_mem_model h 0)) (n := k)
  exact ((hw.eq tag).and (Hierarchy.ordinal_def h hy)).or
    (((hw.eq r).and ((hy.eq ht).and (Tower.sub h ht (Term.param h.infinity)))).or
      (branch_def h hc hw ht hy))

theorem cert_def (h : TransitiveZF M) (hc : Term M c) :
    Definable M fun v => Cert M (c v) := by
  unfold Cert
  apply Tower.ball h hc
  apply Hierarchy.exValue
  apply Hierarchy.exValue
  apply Hierarchy.exValue
  have z := (first M k).weaken.weaken.weaken
  have u := (first M (k+1)).weaken.weaken
  have a := (first M (k+2)).weaken
  have b := first M (k+3)
  exact ((record_term h u a b).eq z).and (step_def h hc.weaken.weaken.weaken.weaken u a b)

end SeedCode

theorem seedCode_def (h : TransitiveZF M) (hw : Term M w) (ht : Term M t) (hy : Term M y) :
    Definable M (fun v => SeedCode M (w v) (t v) (y v)) := by
  unfold SeedCode
  apply Hierarchy.exValue
  have C := first M k
  exact ((SeedCode.record_term h hw.weaken ht.weaken hy.weaken).mem C).and
    (SeedCode.cert_def h C)

end Idempotent_Ultrafilters.Universe
