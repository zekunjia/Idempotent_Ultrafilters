module

public import Idempotent_Ultrafilters.WeakBaireCombiner
public import Idempotent_Ultrafilters.ArithmeticScopeRules

/-! # Arithmetic presentation of a word operation and its requests

The two outputs are constructed together. In the negation case, the
new request is exactly the disjunction of the old open sign with its
avoidance predicate.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

open Scope (Turn)
variable {C : Frame false}

def Present : Op C → Prop
  | .test P _ => C.DefPred P
  | .read => True
  | .neg p | .ex p => Present p
  | .pre f _ p => C.DefFn f ∧ Present p
  | .conj p q => Present p ∧ Present q

theorem Present.branch {P : C.Num → Prop} {n : Numeric C [N] fun e => P e.2}
    {p q : Op C} (hp : C.DefPred P) (a : Present p) (b : Present q) :
    Present (Op.branch P n p q) :=
  show Present (.conj (.neg (.conj (.test P n) p)) (.neg (.conj (.neg (.test P n)) q)))
    from ⟨⟨hp,a⟩,hp,b⟩

variable [Graphs C]

theorem cell_fn {f g : C.Num → C.Num} (a : C.DefFn f) (b : C.DefFn g) :
    C.DefFn (fun z => C.cell (f z) (g z)) :=
  (DefFn.num C 1).pair (a.pair (binary a b Internal.SatLang.clip_pr))

theorem present_update (C : Frame false) [Graphs C] : Present C.update := by
  have l := DefFn.left C
  have r := DefFn.right C
  have tag := l.comp (l.comp r)
  have arg := r.comp (l.comp r)
  have s := r.comp r
  have a := binary s (l.comp arg) Internal.SatLang.termVal_pr
  have b := binary s (r.comp arg) Internal.SatLang.termVal_pr
  have write := binary ((s.comp l).pair ((l.comp arg).comp l)) r writePr
  unfold update
  exact .branch (l.eq (.zero C)) trivial <|
    .branch (tag.eq (.num C 0)) (a.eq b) <|
    .branch (tag.eq (.num C 1)) (a.lt b) <|
    .branch (tag.eq (.num C 3)) ⟨cell_fn arg s,trivial⟩ <|
    .branch (tag.eq (.num C 4))
      ⟨⟨cell_fn (l.comp arg) s,trivial⟩,⟨cell_fn (r.comp arg) s,trivial⟩⟩ <|
    .branch (tag.eq (.num C 5)) ⟨cell_fn ((r.comp arg).comp l) write,trivial⟩
      ⟨(DefFn.zero C).pair (binary s arg Internal.SatLang.termVal_pr),trivial⟩

variable {ι : Type} {E : ι → C.Num → Prop} {p : Op C}

theorem Present.templates (h : Present p) {x w : C.Num → C.Num}
    (a : C.DefFn x) (b : C.DefFn w) :
    Turn C E (fun _ Y z => p.opened (fun i j => Y (C.pair i j)) (x z) (w z)) ∧
    Turn C E (fun _ Y z => p.requests (fun i j => Y (C.pair i j)) (x z) (w z)) := by
  have top : Turn C E (fun _ _ _ => True) :=
    (Turn.pure ((DefFn.id C).eq (.id C))).congr fun _ _ _ => by simp
  induction p generalizing x w with
  | test P _ => exact ⟨.pure ((show C.DefPred P from h).comp a),top⟩
  | read => exact ⟨.prev (a.pair b),top⟩
  | neg p ih =>
    have old := ih h a b
    have avoid : Turn C E (fun _ Y z =>
        C.Avoid (p.opened (fun i j => Y (C.pair i j)) (x z)) (w z)) := by
      apply Turn.all
      exact (Turn.pure ((binary (b.comp (.left C)) (.right C) Word.extendsB_pr).eq
        (.zero C))).imp (ih h (a.comp (.left C)) (.right C)).1.neg
    exact ⟨avoid,old.2.and (old.1.or avoid)⟩
  | conj _ _ ih jh =>
    have u := ih h.1 a b
    have v := jh h.2 a b
    exact ⟨u.1.and v.1,u.2.and v.2⟩
  | ex p ih =>
    refine ⟨?_,(ih h a b).2⟩
    simp only [Op.opened]
    apply Turn.ex
    exact (ih h ((a.comp (.left C)).pair (.right C)) (b.comp (.left C))).1
  | pre f _ _ ih => exact ⟨(ih h.2 (h.1.comp a) b).1,(ih h.2 a b).2⟩

theorem Present.step (h : Present p) : Turn C E (fun _ Y z => p.lift.eval Y z) := by
  apply (h.templates (DefFn.left C) (DefFn.right C)).1.congr
  intro _ Y z
  exact ((p.eval_lift Y (C.left z) (C.right z)).symm.trans (by rw [C.pair_left_right]))

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
