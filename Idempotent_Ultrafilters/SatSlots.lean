module

public import Idempotent_Ultrafilters.SatBasic

/-! # Composing arithmetic graphs without variable capture -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

open Internal

variable {C : Frame indexed} [C.SyntaxLaws] {A : C.Num → Prop} {T : C.Real}

variable {i j : ℕ}

@[simp] theorem slot_self (C : Frame indexed) [C.SyntaxLaws] (i : ℕ) (s m : C.Num) :
    C.slot i (C.put s (C.numeral i) m) = m := by simp [slot]

theorem slot_other (s m : C.Num) (h : i ≠ j) :
    C.slot i (C.put s (C.numeral j) m) = C.slot i s :=
  C.rd_put_ne s _ m (C.numeral_injective.ne h)

def Graph (T : C.Real) (f : C.Num → C.Num) :=
  ∀ i j, Build T fun _ s => f (C.slot i s) = C.slot j s

namespace Graph

variable {f g : C.Num → C.Num}

theorem id (h : C.Clauses A T) : Graph T (fun x => x) :=
  fun i j => (Basic.var C i).eq (Basic.var C j) h

theorem constant (h : C.Clauses A T) (n : ℕ) : Graph T (fun _ => C.numeral n) :=
  fun _ j => (Basic.num C n).eq (Basic.var C j) h

theorem comp (a : Graph T f) (b : Graph T g) (h : C.Clauses A T) :
    Graph T fun x => f (g x) := by
  intro i j
  let k := i+j+1
  have u : i ≠ k := by unfold k; omega
  have v : j ≠ k := by unfold k; omega
  apply (((b i k).and (a k j) h).ex h k).congr
  intro _ s
  simp only [slot_other _ _ u,slot_self,slot_other _ _ v]
  simp

theorem binary (a : Graph T f) (b : Graph T g) (h : C.Clauses A T)
    (op : C.Num → C.Num → C.Num)
    (d : ∀ k l j, Build T fun _ s => op (C.slot k s) (C.slot l s) = C.slot j s) :
    Graph T fun x => op (f x) (g x) := by
  intro i j
  let k := i+j+1
  let l := k+1
  have u : i ≠ k := by unfold k; omega
  have v : j ≠ k := by unfold k; omega
  have w : k ≠ l := by unfold l; omega
  have r : i ≠ l := by unfold l k; omega
  have t : j ≠ l := by unfold l k; omega
  apply ((((a i k).and ((b i l).and (d k l j) h) h).ex h l).ex h k).congr
  intro _ s
  simp only [slot_other _ _ u,slot_other _ _ v,slot_other _ _ w,slot_other _ _ r,
    slot_other _ _ t,slot_self]
  simp

end Graph

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
