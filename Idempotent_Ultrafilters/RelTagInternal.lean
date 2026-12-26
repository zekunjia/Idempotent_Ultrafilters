module

public import Idempotent_Ultrafilters.RelTagValues

/-! # Internal codes of both padded masks and the tagged agreement array -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

theorem padded_mem (h : TransitiveZF M) (mx : raw s ∈ reals M) (a : Bool) :
    padded a s ∈ reals M := by
  have d : Definable M (fun v : Env 1 => num (v 0) ∈ padded a s) := by
    have n := (first M 0).num h
    have z : Number M (fun _ : Env 1 => 0) := Term.param (nat_mem_model h 0)
    have t : Definable M (fun _ : Env 1 => a = true) := by
      cases a
      · exact (eqNat z z).neg.congr fun _ _ => by simp
      · exact (eqNat z z).congr fun _ _ => by simp
    have r : Definable M fun v : Env 1 =>
        ∃ i, num (v 0) = i+1 ∧ i+i ∈ raw s := by
      apply exNat h
      have i := (first M 1).num h
      have x : RealTerm M (fun _ : Env 2 => raw s) := Term.param mx
      exact (eqNat n.lift (i.succ h)).and (FilterTest.digit (plus h i i) x)
    apply (((eqNat n z).and t).or r).congr
    intro v _
    cases num (v 0) <;> simp [pad_zero,pad_succ]
  exact (realAbstraction h (fun _ : Env 0 => fun n => n ∈ padded a s) d).closed
    Fin.elim0 (fun i => Fin.elim0 i)

variable {f}

theorem entry_def (h : TransitiveZF M) (mf : MapCode M f) (mx : raw s ∈ reals M)
    {k : ℕ} {i m : Env k → ℕ} (hi : Number M i) (hm : Number M m) :
    Definable M fun v => tagged f (i v) s (m v) = s.2 (i v) := by
  have x : RealTerm M (fun _ : Env k => raw s) := Term.param mx
  have j := apply_number h (f := f) mf (numbered h hi hm)
  have z : Number M (fun _ : Env k => 0) := Term.param (nat_mem_model h 0)
  have d := (FilterTest.digit ((plus h j j).succ h) x).iff
    (FilterTest.digit ((plus h hi hi).succ h) x)
  have e := eqNat hm z
  apply ((e.and (FilterTest.digit hi x)).or (e.neg.and d)).congr
  intro v _
  by_cases b : m v = 0
  · by_cases a : i v ∈ raw s <;> simp [tagged,b,a]
  · rw [tagged,ite_eq_right b,tail_bit]
    simp only [b,false_and,not_false_eq_true,true_and,false_or]

theorem array_mem (h : TransitiveZF M) (mf : MapCode M f) (mx : raw s ∈ reals M) :
    agreement (tagged f) s ∈ reals M := by
  have hd : Definable M fun v : Env 1 =>
      ∃ i j, num (v 0) = Bases.cell i j ∧ tagged f i s j = s.2 i := by
    apply exNat h
    apply exNat h
    have i := ((first M 1).num h).lift
    have j := (first M 2).num h
    exact (eqNat ((first M 0).num h).lift.lift (numbered h i j)).and (entry_def h mf mx i j)
  exact (realAbstraction h (fun _ : Env 0 => fun n =>
    ∃ i j, n = Bases.cell i j ∧ tagged f i s j = s.2 i) hd).closed Fin.elim0 (fun i => Fin.elim0 i)

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
