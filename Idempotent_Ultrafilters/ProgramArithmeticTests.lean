module

public import Idempotent_Ultrafilters.ProgramArithmetic

/-! # Unary expressions and quantifier-free induction matrices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Model

variable {A : Type} {M : Model A} {f g k : A → A} {P Q : A → Prop}

theorem Test.congr (h : M.Test P) (e : ∀ x, P x ↔ Q x) : M.Test Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ h

theorem Test.neg (h : M.Test P) : M.Test fun x => ¬ P x := .imp h .bot

theorem Test.or (h : M.Test P) (g : M.Test Q) : M.Test fun x => P x ∨ Q x :=
  (h.neg.imp g).congr fun _ => by tauto

theorem Test.const (p : Prop) : M.Test fun _ => p := by
  by_cases hp : p
  · exact (Test.bot (M := M)).neg.congr fun _ => by simp [hp]
  exact (Test.bot (M := M)).congr fun _ => by simp [hp]

namespace Computed

theorem congr (h : M.Computed f) (e : ∀ i, f i = g i) : M.Computed g := funext e ▸ h

theorem unary (p : PRCode 1) (h : M.Computed f) :
    M.Computed (fun i => M.unary p (f i)) := by
  apply Computed.apply p (f := fun j i => v1 (f i) j)
  intro j
  fin_cases j
  exact h

theorem binary (p : PRCode 2) (h : M.Computed f) (a : M.Computed g) :
    M.Computed (fun i => M.binary p (f i) (g i)) := by
  apply Computed.apply p (f := fun j i => v2 (f i) (g i) j)
  intro j
  fin_cases j
  · exact h
  · exact a

theorem ternary (p : PRCode 3) (h : M.Computed f) (a : M.Computed g) (b : M.Computed k) :
    M.Computed (fun i => M.ternary p (f i) (g i) (k i)) := by
  apply Computed.apply p (f := fun j i => v3 (f i) (g i) (k i) j)
  intro j
  fin_cases j
  · exact h
  · exact a
  · exact b

theorem succ (h : M.Computed f) : M.Computed fun x => M.succ (f x) :=
  (h.unary PRCode.succ).congr fun _ => M.unary_succ _

theorem prev (h : M.Computed f) : M.Computed fun x => M.previous (f x) := h.unary pred

theorem plus (h : M.Computed f) (a : M.Computed g) :
    M.Computed fun x => M.plus (f x) (g x) := h.binary add a

theorem minus (h : M.Computed f) (a : M.Computed g) :
    M.Computed fun x => M.minus (f x) (g x) := h.binary sub a

theorem times (h : M.Computed f) (a : M.Computed g) :
    M.Computed fun x => M.times (f x) (g x) := h.binary mul a

theorem branch (h : M.Computed f) (a : M.Computed g) (b : M.Computed k) :
    M.Computed fun x => M.branch (f x) (g x) (k x) := h.ternary choose a b

end Computed

def Le (M : Model A) (x y : A) := M.minus x y = M.zero

def Lt (M : Model A) (x y : A) := ¬ M.Le y x

theorem Computed.le (h : M.Computed f) (a : M.Computed g) :
    M.Test fun x => M.Le (f x) (g x) := (h.minus a).eq (.const _)

theorem Computed.lt (h : M.Computed f) (a : M.Computed g) :
    M.Test fun x => M.Lt (f x) (g x) := (a.le h).neg

end Idempotent_Ultrafilters.Higher.PRCode.Model
