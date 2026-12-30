module

public import Idempotent_Ultrafilters.ArithmeticScopeIteration
public import Idempotent_Ultrafilters.LambdaDefPR

/-! # Uniform arithmetic templates with two independently varying input predicates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {C : Frame}

theorem DefFn.binary {f g : C.Num → C.Num} {u : ℕ → ℕ → ℕ}
    (a : C.DefFn f) (b : C.DefFn g) (r : Primrec₂ u) :
    C.DefFn fun z => C.binary r (f z) (g z) := by
  let l := Primrec.fst.comp Primrec.unpair
  let t := Primrec.snd.comp Primrec.unpair
  apply ((DefFn.primrec C (r.comp l t)).comp (a.pair b)).congr
  intro z
  rw [C.binary_comp r l t]
  exact congrArg₂ (C.binary r) (C.left_pair _ _) (C.right_pair _ _)

namespace Scope

variable {indexed : Bool} {C : Frame indexed} {ι : Type} {A : ι → C.Num → Prop}

/-- Fixed syntax simultaneous in all external inputs i, with access to i
only via the given oracle, and to an arbitrary preceding row. -/
def Turn (C : Frame indexed) (A : ι → C.Num → Prop)
    (P : ι → (C.Num → Prop) → C.Num → Prop) : Prop :=
  ∃ p : Internal.Truth.Expr, ∀ i Y z, C.run (A i) Y p z ↔ P i Y z

namespace Turn

variable {P Q : ι → (C.Num → Prop) → C.Num → Prop}

theorem congr (p : Turn C A P) (e : ∀ i Y z, P i Y z ↔ Q i Y z) : Turn C A Q := by
  obtain ⟨p,hp⟩ := p
  exact ⟨p,fun i Y z => (hp i Y z).trans (e i Y z)⟩

theorem pure {R : C.Num → Prop} (d : C.DefPred R) :
    Turn C A (fun _ _ z => R z) := by
  obtain ⟨p,hp⟩ := d
  exact ⟨p,fun i => hp (A i)⟩

theorem probe {f : C.Num → C.Num} (d : C.DefFn f) :
    Turn C A (fun i _ z => A i (f z)) := by
  obtain ⟨p,hp⟩ := d
  exact ⟨.ex (.conj p (.probe (.right .arg))),fun i Y z => by simp [run,hp]⟩

theorem prev {f : C.Num → C.Num} (d : C.DefFn f) :
    Turn C A (fun _ Y z => Y (f z)) := by
  obtain ⟨p,hp⟩ := d
  exact ⟨.ex (.conj p (.prev (.right .arg))),fun i Y z => by simp [run,hp]⟩

theorem and (p : Turn C A P) (q : Turn C A Q) :
    Turn C A (fun i Y z => P i Y z ∧ Q i Y z) := by
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  exact ⟨.conj p q,fun i Y z => and_congr (hp i Y z) (hq i Y z)⟩

theorem neg (p : Turn C A P) : Turn C A (fun i Y z => ¬ P i Y z) := by
  obtain ⟨p,hp⟩ := p
  exact ⟨.neg p,fun i Y z => not_congr (hp i Y z)⟩

theorem imp (p : Turn C A P) (q : Turn C A Q) :
    Turn C A (fun i Y z => P i Y z → Q i Y z) :=
  (p.and q.neg).neg.congr fun _ _ _ => by tauto

theorem or (p : Turn C A P) (q : Turn C A Q) :
    Turn C A (fun i Y z => P i Y z ∨ Q i Y z) :=
  (p.neg.and q.neg).neg.congr fun _ _ _ => by tauto

theorem iff (p : Turn C A P) (q : Turn C A Q) :
    Turn C A (fun i Y z => P i Y z ↔ Q i Y z) :=
  ((p.imp q).and (q.imp p)).congr fun _ _ _ => by tauto

theorem ex {R : ι → (C.Num → Prop) → C.Num → C.Num → Prop}
    (p : Turn C A (fun i Y z => R i Y (C.left z) (C.right z))) :
    Turn C A (fun i Y z => ∃ w, R i Y z w) := by
  obtain ⟨p,hp⟩ := p
  exact ⟨.ex p,fun _ _ _ => by simp [run,hp]⟩

theorem all {R : ι → (C.Num → Prop) → C.Num → C.Num → Prop}
    (p : Turn C A (fun i Y z => R i Y (C.left z) (C.right z))) :
    Turn C A (fun i Y z => ∀ w, R i Y z w) :=
  (ex (R := fun i Y z w => ¬ R i Y z w) p.neg).neg.congr fun _ _ _ => by simp

end Turn

end Scope

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
