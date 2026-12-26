module

public import Idempotent_Ultrafilters.JumpDefine
public import Idempotent_Ultrafilters.LambdaRankedBase

/-!
# Lifting a certificate generator through a bounded machine run

The standard fuel bound supplies a witness for the existential direction.
Determinism of ordinary evaluation controls all other successful witnesses.
Both facts transfer as numerical statements; the test of the oracle trace is
left unchanged.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

open Internal.Jump.Verification
open Nat.Partrec

def stopped (z : ℕ) : ℕ := if run z = Option.none then 0 else 1

theorem stopped_pr : Primrec stopped :=
  Primrec.ite (Primrec.eq.comp run_primrec (Primrec.const Option.none))
    (Primrec.const 0) (Primrec.const 1)

def output (z : ℕ) := (run z).getD 0

theorem output_pr : Primrec output :=
  Primrec.option_getD.comp run_primrec (Primrec.const 0)

private theorem step_witness {indexed : Bool} (C : Frame indexed) (Y : C.Num → Prop) (n : C.Num) :
    C.jump Y step n ↔ ∃ u, C.unary stopped_pr (C.pair n u) ≠ C.zero ∧
      C.jump Y traceTest (C.unary output_pr (C.pair n u)) := Iff.rfl

private theorem deterministic (n u b y : ℕ)
    (e : run (Nat.pair n (Nat.pair u.unpair.1 b)) = some y)
    (s : stopped (Nat.pair n u) ≠ 0) : output (Nat.pair n u) = y := by
  unfold stopped at s
  unfold output
  cases h : run (Nat.pair n u) with
  | none => exact (s (ite_eq_left h)).elim
  | some z =>
    simp only [run,Nat.unpair_pair] at e h
    exact Part.mem_unique (Code.evaln_sound (Option.mem_def.mpr h))
      (Code.evaln_sound (Option.mem_def.mpr e))

/-- A fuel certificate for an expression producing oracle instructions. -/
structure TraceGenerator (p : Pure) where
  address : Pure
  fuel : ℕ → ℕ
  pr : Primrec fuel
  bound : ∀ a w, run (Nat.pair (address.val fun _ => a) (Nat.pair w (fuel (Nat.pair a w)))) =
    some (p.val fun _ => Nat.pair a w)

namespace TraceGenerator

variable {p : Pure} (g : TraceGenerator p)

private theorem subst_val (t q : Pure) (e : ℕ → ℕ) :
    (t.subst fun _ => q).val e = t.val (fun _ => q.val e) := by
  induction t <;> simp only [Pure.subst,Pure.val, *]

private theorem subst_calc (C : Carrier) (t q : Pure) (e : ℕ → C.Num) :
    C.calc e (t.subst fun _ => q) = C.calc (fun _ => C.calc e q) t := by
  induction t <;> simp only [Pure.subst,Carrier.calc, *]

def total : FiniteTest :=
  let u := Pure.pair Tables.y (.prim g.pr (.pair Tables.x Tables.y))
  Tables.nz (.prim stopped_pr (.pair (g.address.subst fun _ => Tables.x) u))

def sound : FiniteTest :=
  let z := Pure.pair (g.address.subst fun _ => Tables.x) Tables.y
  .imp (Tables.nz (.prim stopped_pr z))
    (.eq (.prim output_pr z) (p.subst fun _ => .pair Tables.x (Tables.fst Tables.y)))

def tests := [g.total,g.sound]

theorem correct (e : ℕ → ℕ) : g.total.val e ∧ g.sound.val e := by
  simp only [total,sound,Tables.nz,Tables.is0,Tables.O,RelFormula.val,subst_val,
    Tables.x,Tables.y,Tables.fst,Pure.pair,Pure.val]
  exact ⟨by simp [stopped,g.bound],deterministic _ (e 1) _ _ (g.bound (e 0) (e 1).unpair.1)⟩

theorem standard : ∀ t ∈ g.tests, FiniteTest.Standard t := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨fun _ _ _ _ => (g.correct _).1,fun _ _ _ _ => (g.correct _).2⟩

theorem indexed_valid (C : Frame) : ∀ t ∈ g.tests, FiniteTest.Valid C.toCarrier t := by
  intro t ht a b c d
  have v (e : ℕ → ℕ) : t.val e := by
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact (g.correct e).1
    · exact (g.correct e).2
  let e := FiniteTest.args C.zero a b c d
  have eq (r : FiniteTest) : FiniteTest.holds C.toCarrier e r ↔ RelFormula.holds C e r := by
    induction r <;> simp_all only [FiniteTest.holds,FiniteTest.withValues,RelFormula.holds]
  exact (eq t).mpr (t.transfer v C e)

variable {indexed : Bool}

theorem realize (C : Frame indexed) (laws : ∀ t ∈ g.tests, FiniteTest.Valid C.toCarrier t)
    (Y : C.Num → Prop) (a : C.Num) :
    C.jump Y step (C.calc (fun _ => a) g.address) ↔
      ∃ w, C.jump Y traceTest (C.calc (fun _ => C.pair a w) p) := by
  let n := C.calc (fun _ => a) g.address
  have right (u : C.Num) (s : C.unary stopped_pr (C.pair n u) ≠ C.zero) :
      C.unary output_pr (C.pair n u) = C.calc (fun _ => C.pair a (C.left u)) p := by
    have t := laws g.sound (by simp [tests]) a u C.zero C.zero
    simp only [sound,Tables.nz,Tables.is0,FiniteTest.holds,FiniteTest.withValues,
      Pure.pair,Carrier.calc,subst_calc] at t
    exact t s
  rw [step_witness]
  constructor
  · rintro ⟨u,s,t⟩
    rw [right u s] at t
    exact ⟨_,t⟩
  · rintro ⟨w,t⟩
    let u := C.pair w (C.unary g.pr (C.pair a w))
    have s : C.unary stopped_pr (C.pair n u) ≠ C.zero := by
      have d := laws g.total (by simp [tests]) a w C.zero C.zero
      simp only [total,Tables.nz,Tables.is0,FiniteTest.holds,FiniteTest.withValues,
        Pure.pair,Carrier.calc,subst_calc] at d
      exact d
    refine ⟨u,s,?_⟩
    rw [right u s,C.left_pair]
    exact t

end TraceGenerator

/-- Specialization to a primitive recursive family of indices. -/
theorem generated_of_bound {f g b : ℕ → ℕ}
    (hf : Primrec f) (hg : Primrec g) (hb : Primrec b)
    (bound : ∀ a w, run (Nat.pair (g a) (Nat.pair w (b (Nat.pair a w)))) =
      some (f (Nat.pair a w)))
    (C : Frame) (Y : C.Num → Prop) (a : C.Num) :
    C.jump Y step (C.unary hg a) ↔ ∃ w, C.jump Y traceTest (C.unary hf (C.pair a w)) := by
  let d : TraceGenerator (.prim hf (.var 0)) := ⟨.prim hg (.var 0),b,hb,bound⟩
  exact d.realize C (d.indexed_valid C) Y a

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
