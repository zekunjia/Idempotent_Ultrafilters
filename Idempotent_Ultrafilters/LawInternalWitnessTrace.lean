module

public import Idempotent_Ultrafilters.LawInternalWitnessBorel
public import Idempotent_Ultrafilters.LawInternalWitnessPair
public import Idempotent_Ultrafilters.RelFamily

/-! # Absolute membership and internal traces of positive codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample

open ForcingName Set Words Rel.Profile.Tag Joint

variable {W : Set V} {r u : Set ℕ} {K : Set Law.Sample}

theorem project_absolute (h : TransitiveZF W) (dc : DependentChoice W)
    (mr : r ∈ reals W) (mu : u ∈ reals W) :
    (∃ w, GCode r (SeedCode.zip u w)) ↔ ∃ w ∈ reals W, GCode r (SeedCode.zip u w) := by
  refine ⟨?_,fun ⟨w,_,a⟩ => ⟨w,a⟩⟩
  rintro ⟨w,a⟩
  let L := {v ∈ reals W | left v = u}
  have ml : family L ∈ W := by
    have i := left_term h ((first W 0).toReal h)
    have c : RealTerm W (fun _ : Env 1 => u) := Term.param mu
    exact (Rel.familyAbstraction h (fun _ : Env 0 => fun v => left v = u)
      ((i.eq c).congr fun _ _ => real_inj.eq_iff)).closed Fin.elim0 (fun i => Fin.elim0 i)
  have b : Certificate.Body L (SeedCode.zip u w) := by
    intro n
    have t : (w ∩ Iio n).Finite := (finite_Iio n).subset inter_subset_right
    refine ⟨_,⟨SeedCode.zip_mem h mu (Two.finite_real h t),left_zip _ _⟩,?_⟩
    intro i hi
    rcases Nat.even_or_odd i with ⟨m,e⟩|⟨m,e⟩
    · rw [e,SeedCode.zip_even,SeedCode.zip_even]
    rw [show i = m+m+1 by omega,SeedCode.zip_odd,SeedCode.zip_odd]
    exact ⟨fun x => x.1,fun x => ⟨x,show m < n by omega⟩⟩
  obtain ⟨v,mv,g,t⟩ := Certificate.reflect h dc mr ml a b
  have e : left v = u := by
    ext i
    obtain ⟨s,⟨_,eq⟩,same⟩ := t (i+i+1)
    rw [← eq]
    exact (same _ (Nat.lt_succ_self _)).symm
  refine ⟨right v,right_mem h mv,?_⟩
  rwa [← e,unzip]

def trace (W : Set V) (K : Set Law.Sample) := {u ∈ reals W | ∃ s ∈ K, raw s = u}

theorem PositiveCode.trace_mem (p : PositiveCode W K) (h : TransitiveZF W)
    (dc : DependentChoice W) : family (trace W K) ∈ W := by
  obtain ⟨r,mr,t⟩ := p
  let Q := fun u => ∃ w ∈ reals W, GCode r (SeedCode.zip u w)
  have e : trace W K = {u ∈ reals W | Q u} := by
    ext u
    apply and_congr_right
    intro mu
    rw [show Q u ↔ _ from (project_absolute h dc mr mu).symm]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (t _).mp hz
    obtain ⟨s,rfl⟩ := raw_onto u
    exact fun a => ⟨s,(t _).mpr a,rfl⟩
  rw [e]
  have x := ((first W 0).toReal h).weaken
  have y := (first W 1).toReal h
  exact (Rel.familyAbstraction h (fun _ : Env 0 => Q)
    (exReal h (fun v w => GCode r (SeedCode.zip (asReal (v 0)) w))
      (gcode_def h mr (SeedCode.zip_term h x y)))).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem mem_trace {z : Law.Sample} :
    raw z ∈ trace W K ↔ raw z ∈ reals W ∧ z ∈ K := by
  exact and_congr_right fun _ => ⟨fun ⟨_,m,e⟩ => (raw_injective e) ▸ m,fun hz => ⟨z,hz,rfl⟩⟩

end Idempotent_Ultrafilters.Universe.Sample
