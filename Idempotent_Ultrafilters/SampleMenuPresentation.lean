module

public import Idempotent_Ultrafilters.SampleMenuPack

/-! # A closed presentation of compatible paired menu readings -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Menu

open ForcingName Rel.Analytic
open scoped symmDiff

variable {W : Set V} {d : Menu}

def certificate (d : Menu) : Predicate := fun A Y z =>
  d.Valid (line z 0) ∧ d.Valid (line z 1) ∧
  A = d.maskSet (line z 0) ∆ d.maskSet (line z 1) ∧
  d.sign (line z 0) ≠ d.sign (line z 1) ∧
  ∀ i m : ℕ, m ∈ Y → line z 2 i ≤ m →
    d.agree (line z 0) i m ∧ d.agree (line z 1) i m

theorem certificate_test (h : TransitiveZF W) (hi : d.Indexed W) :
    ClosedTest W (fun _ : Args 0 => d.certificate) := by
  have option {k : ℕ} {f : Args k → Reading ℕ} (hf : LocalNat W f) (r : ℕ) :
      LocalNat W fun a X Y z => Bases.cell (f a X Y z) (line z r (f a X Y z)) :=
    hf.cell (hf.track h r) h
  have i := LocalNat.arg W (1 : Fin 2)
  have m := LocalNat.arg W (0 : Fin 2)
  have valid (r : ℕ) : ClosedTest W (fun _ : Args 0 => fun _ _ z => d.Valid (line z r)) :=
    (((option i r).test (option m r) hi.compat).close.all h).all h
  have masks : ClosedTest W (fun _ : Args 0 => fun A _ z =>
      A = d.maskSet (line z 0) ∆ d.maskSet (line z 1)) := by
    have j := LocalNat.arg W (0 : Fin 1)
    have p := (option j 0).mem hi.mask
    have q := (option j 1).mem hi.mask
    apply ((j.left.iff ((p.and q.neg).or (q.and p.neg))).close.all h).congr
    intro _ A _ z
    have eq (n : ℕ) : n ∈ d.maskSet (line z 0) ∆ d.maskSet (line z 1) ↔
        (n ∈ d.maskSet (line z 0) ∧ n ∉ d.maskSet (line z 1)) ∨
        (n ∈ d.maskSet (line z 1) ∧ n ∉ d.maskSet (line z 0)) := Set.mem_symmDiff
    exact ⟨fun e => Set.ext fun n => (e n).trans (eq n).symm,
      fun e n => (Set.ext_iff.mp e n).trans (eq n)⟩
  have signs : ClosedTest W (fun _ : Args 0 => fun _ _ z =>
      d.sign (line z 0) ≠ d.sign (line z 1)) := by
    have j := LocalNat.const (d := 0) h 0
    have bit (r : ℕ) := (option j r).mem hi.bit
    apply ((bit 0).iff (bit 1)).neg.close.congr
    exact fun _ _ _ _ => not_congr ⟨propext,Eq.to_iff⟩
  have row (r : ℕ) := (option (i.cell m h) r).mem hi.row
  have rows := ((row 0).and (row 1)).rows h 2
  exact (valid 0).and ((valid 1).and (masks.and (signs.and rows)))

theorem certificate_iff (h : TransitiveZF W) (hi : d.Indexed W)
    (A : Set ℕ) {Y : Set ℕ} (hy : Y ∈ reals W) :
    Projects W d.certificate A Y ↔ d.Joint W A Y := by
  constructor
  · rintro ⟨z,hz,es,et,ea,eb,er⟩
    exact ⟨_,_,line_mem h hz 0,line_mem h hz 1,es,et,ea,eb,
      fun j => ⟨line z 2 j,fun m hm e => (er j m e hm).1⟩,
      fun j => ⟨line z 2 j,fun m hm e => (er j m e hm).2⟩⟩
  · rintro ⟨s,t,hs,ht,es,et,ea,eb,rs,rt⟩
    obtain ⟨k,hk,er⟩ := bound h hi hs ht hy rs rt
    obtain ⟨z,hz,eqs,eqt,eqk⟩ := combine h hs ht hk
    refine ⟨z,hz,?_⟩
    unfold certificate
    rw [eqs,eqt,eqk]
    exact ⟨es,et,ea,eb,er⟩

theorem presentation (h : TransitiveZF W) (hi : d.Indexed W) :
    ∃ P : Predicate, Internal W P ∧ PrefixClosed W P ∧
      ∀ A ∈ reals W, ∀ Y ∈ reals W, Projects W P A Y ↔ d.Joint W A Y := by
  obtain ⟨a,b⟩ := (certificate_test h hi).spec h Fin.elim0
  exact ⟨d.certificate,a,b,fun A _ _ hy => certificate_iff h hi A hy⟩

end Idempotent_Ultrafilters.Universe.Sample.Menu
