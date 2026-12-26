module

public import Idempotent_Ultrafilters.SatBuild

/-! # Arithmetic terms and atomic formulas in a satisfaction table -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

open Internal

variable {C : Frame indexed} {A : C.Num → Prop} {T : C.Real}

def slot (C : Frame indexed) (i : ℕ) (s : C.Num) := C.rd s (C.numeral i)

def Basic (C : Frame indexed) (f : C.Num → C.Num) : Prop :=
  ∃ t : C.Num, ∀ s, C.tv s t = f s

namespace Basic

variable {f g : C.Num → C.Num}

theorem var (C : Frame indexed) [C.SyntaxLaws] (i : ℕ) : C.Basic (C.slot i) :=
  ⟨C.unary SatLang.var_pr (C.numeral i),fun s => C.tv_var s _⟩

theorem num (C : Frame indexed) [C.SyntaxLaws] (i : ℕ) : C.Basic (fun _ => C.numeral i) := by
  induction i with
  | zero => exact ⟨C.numeral SatLang.zero,fun s => C.tv_zero s⟩
  | succ i ih =>
    obtain ⟨a,h⟩ := ih
    exact ⟨C.unary SatLang.succ_pr a, fun s => by rw [tv_succ,h]; rfl⟩

theorem add [C.SyntaxLaws] (a : C.Basic f) (b : C.Basic g) :
    C.Basic fun s => C.binary Primrec.nat_add (f s) (g s) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  exact ⟨C.binary SatLang.add_pr i j, fun s => by rw [tv_add,u,v]⟩

theorem mul [C.SyntaxLaws] (a : C.Basic f) (b : C.Basic g) :
    C.Basic fun s => C.binary Primrec.nat_mul (f s) (g s) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  exact ⟨C.binary SatLang.mul_pr i j, fun s => by rw [tv_mul,u,v]⟩

theorem eq (a : C.Basic f) (b : C.Basic g) (h : C.Clauses A T) :
    Build T fun _ s => f s = g s := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  refine ⟨fun _ => C.pair (C.numeral 0) (C.pair i j), .const _, fun _ _ _ s => ?_⟩
  exact (h.eqn _ _ _).trans (by rw [u,v])

theorem lt (a : C.Basic f) (b : C.Basic g) (h : C.Clauses A T) :
    Build T fun _ s => C.LT (f s) (g s) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  refine ⟨fun _ => C.pair (C.numeral 1) (C.pair i j), .const _, fun _ _ _ s => ?_⟩
  exact (h.less _ _ _).trans (by rw [u,v])

theorem probe (a : C.Basic f) (h : C.Clauses A T) : Build T fun _ s => A (f s) := by
  obtain ⟨i,u⟩ := a
  refine ⟨fun _ => C.pair (C.numeral 2) i, .const _, fun _ _ _ s => ?_⟩
  exact (h.pred _ _ _ (.inl rfl)).trans (by rw [u])

end Basic

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
