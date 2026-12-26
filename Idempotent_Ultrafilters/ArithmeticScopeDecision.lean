module

public import Idempotent_Ultrafilters.ArithmeticScopeRules

/-!
# Explicit decision tests for each finite operation

A single word handles all negations at the current input to an operation.
The read addresses at lower nodes may change. Requiring these decisions
for all numerical inputs therefore suffices, including under projection.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op

variable {C : Frame} {A : C.Num → C.Num → Prop}

/-- The numerical tests and changes of argument have parameter-free graphs. -/
def Presented : Op C → Prop
  | .test P _ => C.DefPred P
  | .read => True
  | .neg p | .ex p => p.Presented
  | .pre f _ p => C.DefFn f ∧ p.Presented
  | .conj p q => p.Presented ∧ q.Presented

def needs : Op C → (C.Num → C.Num → Prop) → C.Num → C.Num → Prop
  | .test .. | .read => fun _ _ _ => True
  | .neg p => fun O z w => p.needs O z w ∧ C.Decision (p.opened O z) w
  | .conj p q => fun O z w => p.needs O z w ∧ q.needs O z w
  | .ex p | .pre _ _ p => p.needs

theorem needs_dense (p : Op C) (u : ∀ z, C.Up (A z)) (z : C.Num) :
    C.Up (p.needs A z) ∧ C.Dense (p.needs A z) := by
  induction p with
  | test | read => exact ⟨fun _ _ _ h => h,fun w => ⟨w,C.prefix_refl w,trivial⟩⟩
  | ex _ ih | pre _ _ _ ih => exact ih
  | neg p ih => exact ⟨ih.1.inter (decision_up (p.up u z)),
      ih.2.inter (C.decision_dense _) ih.1⟩
  | conj _ _ ih jh => exact ⟨ih.1.inter jh.1,ih.2.inter jh.2 ih.1⟩

private theorem hits_left {X : C.Real} {P Q : C.Num → Prop}
    (m : C.Hits X (fun z => P z ∧ Q z)) : C.Hits X P := by
  obtain ⟨w,f,g,_⟩ := m
  exact ⟨w,f,g⟩

private theorem hits_right {X : C.Real} {P Q : C.Num → Prop}
    (m : C.Hits X (fun z => P z ∧ Q z)) : C.Hits X Q := by
  obtain ⟨w,f,_,g⟩ := m
  exact ⟨w,f,g⟩

theorem eval_of_needs {X : C.Real} {Y : C.Num → Prop}
    (u : ∀ z, C.Up (A z)) (a : ∀ z, Y z ↔ C.Hits X (A z)) (p : Op C)
    (m : ∀ z, C.Hits X (p.needs A z)) (z : C.Num) :
    p.eval Y z ↔ C.Hits X (p.opened A z) := by
  induction p generalizing z with
  | test P _ => exact ⟨fun e => ⟨_,C.empty_along X,e⟩,fun ⟨_,_,e⟩ => e⟩
  | read => exact a z
  | neg p ih =>
    exact (not_congr (ih (fun j => hits_left (m j)) z)).trans
      (hits_avoid (p.up u z) (hits_right (m z)))
  | conj p q ih jh =>
    refine (and_congr (ih (fun j => hits_left (m j)) z)
      (jh (fun j => hits_right (m j)) z)).trans ?_
    exact ⟨fun ⟨b,c⟩ => b.inter c (p.up u z) (q.up u z),fun r => ⟨hits_left r,hits_right r⟩⟩
  | ex p ih =>
    rw [eval]
    refine (exists_congr fun j => ih m (C.pair z j)).trans ?_
    exact ⟨fun ⟨j,w,d,t⟩ => ⟨w,d,j,t⟩,fun ⟨w,d,j,t⟩ => ⟨j,w,d,t⟩⟩
  | pre f _ _ ih => exact ih m (f z)

open Scope

variable {ι : Type} {E : ι → C.Num → Prop} {p : Op C}

theorem Presented.opened (h : p.Presented) {x w : C.Num → C.Num}
    (a : C.DefFn x) (b : C.DefFn w) :
    Turn C E (fun _ Y z => p.opened (fun i j => Y (C.pair i j)) (x z) (w z)) := by
  induction p generalizing x w with
  | test P _ =>
    change C.DefPred P at h
    exact .pure (h.comp a)
  | read => exact .prev (a.pair b)
  | neg p ih =>
    simp only [Op.opened]
    apply Turn.all
    exact (Turn.pure (((b.comp (.left C)).binary (.right C) Word.extendsB_pr).eq
      (.zero C))).imp (ih h (a.comp (.left C)) (.right C)).neg
  | conj _ _ ih jh => exact (ih h.1 a b).and (jh h.2 a b)
  | ex p ih =>
    simp only [Op.opened]
    apply Turn.ex
    exact ih h ((a.comp (.left C)).pair (.right C)) (b.comp (.left C))
  | pre f _ _ ih => exact ih h.2 (h.1.comp a) b

theorem Presented.step (h : p.Presented) :
    Turn C E (fun _ Y z => p.lift.eval Y z) := by
  apply (h.opened (DefFn.left C) (DefFn.right C)).congr
  intro _ Y z
  exact ((p.eval_lift Y (C.left z) (C.right z)).symm.trans (by rw [C.pair_left_right]))

theorem Presented.tests (h : p.Presented) {x w : C.Num → C.Num}
    (a : C.DefFn x) (b : C.DefFn w) :
    Turn C E (fun _ Y z => p.needs (fun i j => Y (C.pair i j)) (x z) (w z)) := by
  induction p with
  | test | read =>
    exact (Turn.pure ((DefFn.id C).eq (.id C))).congr fun _ _ _ => by simp [needs]
  | neg p ih =>
    have hp : p.Presented := h
    apply (ih h).and
    have hn : (Op.neg p).Presented := hp
    exact (hp.opened a b).or (hn.opened a b)
  | ex _ ih => exact ih h
  | pre _ _ _ ih => exact ih h.2
  | conj _ _ ih jh => exact (ih h.1).and (jh h.2)

theorem Presented.branch {P : C.Num → Prop} {d : Numeric C [N] fun e => P e.2}
    {q : Op C} (hp : C.DefPred P) (a : p.Presented) (b : q.Presented) :
    (Op.branch P d p q).Presented :=
  show Presented (.conj (.neg (.conj (.test P d) p)) (.neg (.conj (.neg (.test P d)) q)))
    from ⟨⟨hp,a⟩,hp,b⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {C : Frame}

theorem DefFn.cell {f g : C.Num → C.Num} (a : C.DefFn f) (b : C.DefFn g) :
    C.DefFn (fun z => C.cell (f z) (g z)) :=
  (DefFn.num C 1).pair (a.pair (a.binary b Internal.SatLang.clip_pr))

theorem update_presented (C : Frame) : C.update.Presented := by
  have l := DefFn.left C
  have r := DefFn.right C
  have tag := l.comp (l.comp r)
  have arg := r.comp (l.comp r)
  have s := r.comp r
  have a := s.binary (l.comp arg) Internal.SatLang.termVal_pr
  have b := s.binary (r.comp arg) Internal.SatLang.termVal_pr
  have write := ((s.comp l).pair ((l.comp arg).comp l)).binary r writePr
  unfold update
  exact .branch (l.eq (.zero C)) trivial <|
    .branch (tag.eq (.num C 0)) (a.eq b) <|
    .branch (tag.eq (.num C 1)) (a.lt b) <|
    .branch (tag.eq (.num C 3)) ⟨arg.cell s,trivial⟩ <|
    .branch (tag.eq (.num C 4))
      ⟨⟨(l.comp arg).cell s,trivial⟩,⟨(r.comp arg).cell s,trivial⟩⟩ <|
    .branch (tag.eq (.num C 5)) ⟨((r.comp arg).comp l).cell write,trivial⟩
      ⟨(DefFn.zero C).pair (s.binary arg Internal.SatLang.termVal_pr),trivial⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
