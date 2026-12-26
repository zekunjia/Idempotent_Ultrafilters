module

public import Idempotent_Ultrafilters.FcElementaryFrame
public import Idempotent_Ultrafilters.FcElementaryModel
public import Idempotent_Ultrafilters.LambdaNumericLogic

/-! # Families of finite-arity values along numerical substitutions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Ty
open Lambda.Henkin (Frame)

variable {C : Chain .elementary} {D : Lambda.Ctx} {k : ℕ} {d : C.Framed false}

def Tracks (d : C.Framed false) (D : Lambda.Ctx) {k : ℕ}
    (v : Frame.Args d.model D → Elem C (low k)) :=
  ∀ s : C.Num → Frame.Args d.model D, Frame.Signal d.model D s →
    ∃ u : Elem C (low (k+1)), ∀ i, apply C 0 (low k) u i = v (s i)

theorem Tracks.const (x : Elem C (low k)) : Tracks d D (fun _ => x) :=
  fun _ _ => ⟨C.constant x, C.constant_app x⟩

theorem Tracks.app {v : Frame.Args d.model D → Elem C (low (k+1))}
    {x : Frame.Args d.model D → C.Num} (a : Tracks d D v) (b : Tracks d D x) :
    Tracks d D (fun z => apply C 0 (low k) (v z) (x z)) := by
  intro s h
  obtain ⟨u,e⟩ := a s h
  obtain ⟨t,r⟩ := b s h
  exact ⟨C.dist u t,fun i => (C.dist_app u t i).trans (congrArg₂ (apply C 0 (low k))
    (e i) (r i))⟩

def Runs (d : C.Framed false) (D : Lambda.Ctx)
    (e : Frame.Args d.model D → Assignment C.tower Γ) :=
  ∀ {j} (v : Var Γ (low j)), Tracks d D fun z => embed C (e z v)

theorem Runs.numeric {e : Frame.Args d.model D → Assignment C.tower Γ} (a : Runs d D e)
    {t : Term Γ (low k)} (h : Numeric t) :
    Tracks d D fun z => C.val (e z) t := by
  induction h generalizing D with
  | var v => exact a v
  | num n => exact Tracks.const (C.numeral n)
  | @prim j f p => exact Tracks.const (C.val C.emptyAssignment (.prim j f p))
  | app _ _ ih jh => exact (ih a).app (jh a)

theorem Runs.more {e : Frame.Args d.model D → Assignment C.tower Γ} (a : Runs d D e)
    {r : C.Num → Thread C.tower N} (hr : ∀ n, embed C (r n) = n) :
    Runs d (Lambda.N::D) fun z => Assignment.cons (r z.2) (e z.1) := by
  intro j v s h
  cases v with
  | here =>
    obtain ⟨u,w⟩ := h .zero
    exact ⟨u,fun i => (w i).trans (hr _).symm⟩
  | there v =>
    exact a v (fun i => (s i).1) (fun w => h w.succ)

def Agree (x y : Assignment C.tower Γ) :=
  ∀ {j} (v : Var Γ (low j)), embed C (x v) = embed C (y v)

theorem Agree.cons {x y : Assignment C.tower Γ} (a : Agree (C := C) x y)
    {u v : Thread C.tower N} (b : embed C u = embed C v) :
    Agree (C := C) (Assignment.cons u x) (Assignment.cons v y) := by
  intro j i
  cases i with
  | here => exact b
  | there i => exact a i

variable {x y : Assignment C.tower Γ} (a : Agree (C := C) x y)
include a

theorem Agree.value {t : Term Γ (low k)} (b : Numeric t) :
    C.val x t = C.val y t := by
  induction b with
  | var v => exact a v
  | num | prim => rfl
  | app _ _ ih jh =>
    erw [val_app,val_app,ih,jh]
    rfl

theorem Agree.form {p : Form Γ} (b : Elementary p) : C.Holds x p ↔ C.Holds y p := by
  induction b with
  | eq h g => rw [holds_eq,holds_eq,a.value h,a.value g]
  | bot => exact iff_of_false holds_bot holds_bot
  | and _ _ ih jh => rw [holds_and,holds_and,ih a,jh a]
  | imp _ _ ih jh => rw [holds_imp,holds_imp,ih a,jh a]
  | all _ ih =>
    rw [holds_all,holds_all]
    exact forall_congr' fun _ => ih (a.cons rfl)
  | ex _ ih =>
    rw [holds_ex,holds_ex]
    exact exists_congr fun _ => ih (a.cons rfl)

end Idempotent_Ultrafilters.Higher.Fc.Henkin.Chain
