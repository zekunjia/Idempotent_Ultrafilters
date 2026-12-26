module

public import Idempotent_Ultrafilters.BasisNode

/-! # Internally coded extensions of a countable family of additive bases -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BasisNode

open ForcingName Bases Track

variable {M : Set V} {k : ℕ} {A T : Set ℕ} {c i a : Env k → ℕ}

private theorem fixed (h : TransitiveZF M) (n : ℕ) : Number M fun _ : Env k => n :=
  Term.param (nat_mem_model h n)

private theorem slot_def (h : TransitiveZF M) (hi : Number M i) (ha : Number M a) :
    Number M fun v => slot (i v) (a v) :=
  numbered h (fixed h 1) (numbered h hi ha)

private theorem ref_def (h : TransitiveZF M) (hi : Number M i) (ha : Number M a) :
    Number M fun v => ref (i v) (a v) :=
  numbered h (fixed h 2) (numbered h hi ha)

private theorem shorter (h : TransitiveZF M) (hc : Number M c) (hi : Number M i) :
    Definable M fun v => i v < size (c v) :=
  (hi.mem (size_def h hc)).congr fun _ _ => nat_mem

private theorem nz (h : TransitiveZF M) (hc : Number M c) (hi : Number M i) :
    Definable M fun v => entry (c v) (i v) ≠ 0 :=
  (((entry_def h hc hi).eq (fixed h 0)).congr (Q := fun v => entry (c v) (i v) = 0)
    fun _ _ => nat_inj.eq_iff).neg

private theorem seen_def (h : TransitiveZF M) (hc : Number M c) (hi : Number M i) (ha : Number M a) :
    Definable M fun v => Seen (size (c v)) (entry (c v)) (i v) (a v) :=
  (shorter h hc (slot_def h hi ha)).and (nz h hc (slot_def h hi ha))

private theorem must_def (h : TransitiveZF M) (hc : Number M c) (hi : Number M i) (ha : Number M a) :
    Definable M fun v => Must (size (c v)) (entry (c v)) (i v) (a v) :=
  (shorter h hc (slot_def h hi ha)).imp (nz h hc (slot_def h hi ha))

theorem check_def (h : TransitiveZF M) (ma : A ∈ reals M) (mt : T ∈ reals M) (hc : Number M c) :
    Definable M fun v => Check A T (size (c v)) (entry (c v)) := by
  unfold Check
  have r := hc.lift
  have u := r.lift.lift
  have i := (first M k).num h
  have j := (first M (k+1)).num h
  have a := (first M (k+2)).num h
  apply Definable.and
  · apply allNat h
    have p := numbered h (fixed h 0) i
    exact (shorter h r p).imp (must_def h r i (entry_def h r p))
  apply Definable.and
  · apply allNat h
    exact (seen_def h r i (fixed h 0)).neg
  apply Definable.and
  · apply allNat h
    apply allNat h
    apply allNat h
    exact (Diagonal.le i.lift.lift j.lift).imp ((seen_def h u j.lift a).imp
      (must_def h u i.lift.lift a))
  apply Definable.and
  · apply allNat h
    apply allNat h
    apply allNat h
    exact (seen_def h u i.lift.lift j.lift).imp
      ((seen_def h u (entry_def h u (slot_def h i.lift.lift j.lift)) a).imp
        (must_def h u i.lift.lift (plus h j.lift a)))
  apply Definable.and
  · apply allNat h
    apply allNat h
    have p : RealTerm M fun _ : Env (k+2) => A := Term.param ma
    exact (seen_def h r.lift (fixed h 0) i.lift).imp
      ((seen_def h r.lift (fixed h 0) j).imp ((FilterTest.digit i.lift p).iff (FilterTest.digit j p)))
  apply allNat h
  apply allNat h
  apply allNat h
  have q := ref_def h i.lift.lift j.lift
  have t : RealTerm M fun _ : Env (k+3) => T := Term.param mt
  have membership := FilterTest.digit (numbered h i.lift.lift (numbered h j.lift a)) t
  exact (shorter h u q).imp ((seen_def h u (entry_def h u q) a).imp membership)

theorem reflect (h : TransitiveZF M) (ma : A ∈ reals M) (mt : T ∈ reals M)
    {S : Set ℕ} (hb : Basis S) (hd : Decides S A) (he : ∀ t, Below S (row T t)) :
    ∃ U ∈ reals M, Basis U ∧ Decides U A ∧ ∀ t, Below U (row T t) := by
  obtain ⟨u,hu⟩ := witness hb hd he
  obtain ⟨s,us,hs⟩ := numerical_search h (Q := Check A T) (fun i => check_def h ma mt i)
    (local_check A T) (fun _ _ _ le e => weaken e le (fun _ _ => rfl)) hu
  have b : RealTerm M fun _ : Env 0 => bits s := by
    apply realAbstraction h (fun _ j => s (cell 1 j) ≠ 0)
    have arg := numbered h (fixed h 1) ((first M 0).num h)
    exact (((us arg).eq (fixed h 0)).congr (Q := fun v => s (cell 1 (num (v 0))) = 0)
      fun _ _ => nat_inj.eq_iff).neg
  exact ⟨_,b.closed Fin.elim0 (fun i => Fin.elim0 i),result hs⟩

theorem extend_internal (h : TransitiveZF M) (ma : A ∈ reals M) (mt : T ∈ reals M)
    (hb : ∀ i, Basis (row T i))
    (hd : ∀ i j, ∃ k, Below (row T k) (row T i) ∧ Below (row T k) (row T j)) :
    ∃ U ∈ reals M, Basis U ∧ Decides U A ∧ ∀ i, Below U (row T i) := by
  obtain ⟨S,b,d,e⟩ := Bases.extend hb hd A
  exact reflect h ma mt b d e

end Idempotent_Ultrafilters.Universe.BasisNode
