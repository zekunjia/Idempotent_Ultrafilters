module

public import Idempotent_Ultrafilters.RegularLebesgueChoices
public import Idempotent_Ultrafilters.LawBorelBody

/-! # Internal codes for the compact cores and their countable unions

Membership on arbitrary ambient binary sequences is tested by the
model's trees. A common external branch of opposite signs would give
a common internal branch by dependent choice.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue

open ForcingName Set

variable {M : Set V} {A : Mixed.Family} {z : V} {b : Bool} {s : ℕ → V}

theorem valid.closed (e : valid M A z b) (h : TransitiveZF M) (mz : z ∈ M) :
    Closed M (side M z b) := by
  refine ⟨?_,fun _ m => m.1,fun X mx a => ⟨mx,(e X mx).1 a⟩⟩
  have m : PairProjection.part b z ∈ M :=
    (coord h (z := fun _ : Env 0 => z) (Term.param mz) b).closed Fin.elim0 (fun i => Fin.elim0 i)
  exact (Rel.familyAbstraction h (fun _ : Env 0 => fun X => real X ∈ PairProjection.part b z)
    (((first M 0).toReal h).mem (Term.param m))).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem valid.sign (e : valid M A z b) {X} (m : X ∈ side M z b) :
    X ∈ A ↔ b = true := (e X m.1).2 m.2

theorem body_iff (K : Mixed.Family) (x : ℕ → Bool) :
    x ∈ body K ↔ ∀ n, fits K n (bits x) := by
  rw [body,mem_iInter]
  refine forall_congr' fun n => ?_
  exact ⟨fun ⟨X,m,d⟩ => ⟨X,m,fun i hi => d ⟨i,hi⟩⟩,
    fun ⟨X,m,d⟩ => ⟨X,m,fun i => d i i.isLt⟩⟩

private theorem fits_congr {K : Mixed.Family} {n : ℕ} {X Y : Set ℕ}
    (a : ∀ i < n, i ∈ X ↔ i ∈ Y) : fits K n X ↔ fits K n Y :=
  ⟨fun ⟨Z,m,d⟩ => ⟨Z,m,fun i hi => (d i hi).trans (a i hi)⟩,
    fun ⟨Z,m,d⟩ => ⟨Z,m,fun i hi => (d i hi).trans (a i hi).symm⟩⟩

theorem opposite (h : TransitiveZF M) (dc : DependentChoice M)
    {w : V} (mz : z ∈ M) (mw : w ∈ M) (p : valid M A z true) (q : valid M A w false) :
    Disjoint (body (side M z true)) (body (side M w false)) := by
  have g : ∃ r ∈ reals M, ∀ X, Sample.GCode r X ↔ ∀ n, fits (side M z true) n X := by
    have a := Sample.gcode_of_local h (F := fun n _ => fits (side M z true) n)
      (R := fun n _ k => n = k)
      (fun hn _ hx => fits_def h (z := fun _ => z) (Term.param mz) true hn hx)
      (fun hn _ hk => (hn.eq hk).congr fun _ _ => nat_inj.eq_iff)
      (fun _ _ => ⟨_,rfl⟩) (by rintro _ _ _ rfl _ _ e; exact fits_congr e)
    simpa using a
  obtain ⟨r,mr,read⟩ := g
  apply disjoint_left.mpr
  intro x a d
  obtain ⟨Y,my,c,t⟩ := Sample.Certificate.reflect h dc mr (q.closed h mw).1
    ((read _).mpr ((body_iff _ _).mp a)) ((body_iff _ _).mp d)
  have yes := p.sign ⟨my,(p Y my).1 ((read Y).mp c)⟩
  have no := q.sign ⟨my,(q Y my).1 t⟩
  exact Bool.false_ne_true (no.mp (yes.mpr rfl))

def hull (M : Set V) (s : ℕ → V) (b : Bool) :=
  ⋃ j, body (side M (s j) b)

theorem complement_code (h : TransitiveZF M) (ms : omegaGraph s ∈ M) (b : Bool) :
    ∃ r ∈ reals M, ∀ x, Sample.GCode r (bits x) ↔ x ∉ hull M s b := by
  obtain ⟨r,mr,e⟩ := Sample.gcode_of_local h
    (F := fun j n X => ¬ fits (side M (s j) b) n X) (R := fun _ n k => n = k)
    (fun hj hn hx => (fits_def h (Diagonal.term h ms hj) b hn hx).neg)
    (fun _ hn hk => (hn.eq hk).congr fun _ _ => nat_inj.eq_iff)
    (fun _ _ => ⟨_,rfl⟩) (by rintro _ _ _ rfl _ _ a; exact not_congr (fits_congr a))
  refine ⟨r,mr,fun x => ?_⟩
  simp only [e,hull,mem_iUnion,body_iff,not_exists,not_forall]

end Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue
