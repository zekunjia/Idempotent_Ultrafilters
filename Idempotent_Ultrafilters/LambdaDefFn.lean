module

public import Idempotent_Ultrafilters.LambdaTemplate

/-!
# Parameter-free definitions in the internal template language

The defining formulas work uniformly for both predicate arguments.
A function is defined by its graph on the whole numerical domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool} (C : Frame indexed)

@[simp] theorem pair_left_right {indexed : Bool} (C : Frame indexed) (z : C.Num) : C.pair (C.left z) (C.right z) = z := by
  cases indexed with
  | false => exact (C.localRules rfl).surj z C.zero C.zero C.zero
  | true =>
    exact C.arith (.bin Primrec₂.natPair (.prim (Primrec.fst.comp Primrec.unpair) (.var 0))
      (.prim (Primrec.snd.comp Primrec.unpair) (.var 0))) (.var 0)
      (fun x => Nat.pair_unpair (x 0)) (fun _ => z)

def DefFn (f : C.Num → C.Num) : Prop :=
  ∃ q : Internal.Truth.Expr, ∀ B Y z w, C.run B Y q (C.pair z w) ↔ f z = w

def DefPred (P : C.Num → Prop) : Prop :=
  ∃ q : Internal.Truth.Expr, ∀ B Y z, C.run B Y q z ↔ P z

namespace DefFn

private def onLeft : Internal.Truth.Term → Internal.Truth.Term
  | .arg => .left .arg
  | .num n => .num n
  | .add a b => .add (onLeft a) (onLeft b)
  | .mul a b => .mul (onLeft a) (onLeft b)
  | .pair a b => .pair (onLeft a) (onLeft b)
  | .left a => .left (onLeft a)
  | .right a => .right (onLeft a)

private theorem onLeft_value (t : Internal.Truth.Term) (z : C.Num) :
    C.value (onLeft t) z = C.value t (C.left z) := by
  induction t <;> simp_all [onLeft]

theorem term (t : Internal.Truth.Term) : C.DefFn (C.value t) := by
  refine ⟨.eq (onLeft t) (.right .arg),fun _ _ z w => ?_⟩
  simp [run,onLeft_value]

theorem id : C.DefFn (fun z => z) :=
  (_root_.funext (C.value_arg)) ▸ term C .arg

theorem left : C.DefFn C.left := by
  have e : C.value (.left .arg) = C.left := by funext z; simp
  rw [← e]
  exact term C _

theorem right : C.DefFn C.right := by
  have e : C.value (.right .arg) = C.right := by funext z; simp
  rw [← e]
  exact term C _

theorem num (k : ℕ) : C.DefFn (fun _ => C.numeral k) :=
  (_root_.funext (C.value_num k)) ▸ term C (.num k)

theorem zero : C.DefFn (fun _ => C.zero) := num C 0

theorem succ (C : Frame) : C.DefFn C.succ := by
  have e : C.value (.add .arg (.num 1)) = C.succ := by
    funext z
    exact C.arith (.prim (Internal.Truth.Term.add .arg (.num 1)).primrec (.var 0))
      (.succ (.var 0)) (fun _ => rfl) (fun _ => z)
  rw [← e]
  exact term C _

variable {C} {f g : C.Num → C.Num}

theorem comp (a : C.DefFn f) (b : C.DefFn g) : C.DefFn fun z => f (g z) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  refine ⟨.ex (.conj (.atArg (.pair (.left (.left .arg)) (.right .arg)) q)
    (.atArg (.pair (.right .arg) (.right (.left .arg))) p)),fun B Y z w => ?_⟩
  simp [run,hp,hq]

theorem pair (a : C.DefFn f) (b : C.DefFn g) : C.DefFn fun z => C.pair (f z) (g z) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  refine ⟨.conj (.atArg (.pair (.left .arg) (.left (.right .arg))) p)
    (.atArg (.pair (.left .arg) (.right (.right .arg))) q),fun B Y z w => ?_⟩
  simp only [run,value_pair,value_left,value_right,value_arg,left_pair,right_pair,hp,hq]
  constructor
  · rintro ⟨h,k⟩
    rw [h,k,pair_left_right]
  · rintro rfl
    simp

end DefFn

variable {C} {P Q : C.Num → Prop} {f g : C.Num → C.Num}

theorem DefPred.comp (a : C.DefPred P) (b : C.DefFn f) : C.DefPred fun z => P (f z) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  refine ⟨.ex (.conj q (.atArg (.right .arg) p)),fun B Y z => ?_⟩
  simp [run,hp,hq]

theorem DefFn.eq (a : C.DefFn f) (b : C.DefFn g) : C.DefPred fun z => f z = g z := by
  have d : C.DefPred fun z => C.left z = C.right z :=
    ⟨.eq (.left .arg) (.right .arg),fun _ _ _ => by simp [run]⟩
  simpa using d.comp (a.pair b)

theorem DefFn.lt (a : C.DefFn f) (b : C.DefFn g) :
    C.DefPred fun z => C.LT (f z) (g z) := by
  have d : C.DefPred fun z => C.LT (C.left z) (C.right z) :=
    ⟨.lt (.left .arg) (.right .arg),fun _ _ _ => by simp [run]⟩
  simpa using d.comp (a.pair b)

namespace DefPred

theorem and (a : C.DefPred P) (b : C.DefPred Q) : C.DefPred fun z => P z ∧ Q z := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨.conj p q,fun B Y z => and_congr (hp B Y z) (hq B Y z)⟩

theorem neg (a : C.DefPred P) : C.DefPred fun z => ¬ P z := by
  obtain ⟨p,hp⟩ := a
  exact ⟨.neg p,fun B Y z => not_congr (hp B Y z)⟩

theorem congr (a : C.DefPred P) (h : ∀ z, P z ↔ Q z) : C.DefPred Q :=
  (_root_.funext fun z => propext (h z)) ▸ a

theorem imp (a : C.DefPred P) (b : C.DefPred Q) : C.DefPred fun z => P z → Q z :=
  (a.and b.neg).neg.congr fun _ => by tauto

theorem ex {P : C.Num → C.Num → Prop} (d : C.DefPred fun i => P (C.left i) (C.right i)) :
    C.DefPred fun z => ∃ m, P z m := by
  obtain ⟨p,hp⟩ := d
  exact ⟨.ex p,fun B Y z => by simp [run,hp]⟩

theorem all {P : C.Num → C.Num → Prop} (d : C.DefPred fun i => P (C.left i) (C.right i)) :
    C.DefPred fun z => ∀ m, P z m :=
  (ex (P := fun z m => ¬ P z m) d.neg).neg.congr fun _ => by simp

end DefPred

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
