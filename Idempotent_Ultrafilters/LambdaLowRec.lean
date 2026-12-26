module

public import Idempotent_Ultrafilters.LambdaLowSeen

/-!
# Congruence of numerical recursion along a deciding diagram

Two transition terms need only agree on each pair of numerical arguments.
There need not be a common stage at which their agreement is established.
Induction inside the diagram, not induction on the external natural numbers,
then compares the two recursions at every numerical thread.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

open Filter Henkin

variable {rules : ArithmeticRules}

variable {A : Tower} {Γ : Ctx} {C : Diagram (logic rules)}

def tzero : Thread A N := ⟨fun _ => .zero, Eventually.of_forall fun _ => rfl⟩

def tsucc (k : Thread A N) : Thread A N where
  val n := (k.val n).succ
  stable := k.stable.mono fun _ h => congrArg Term.succ h

def iter (a : Thread A N) (f : Thread A (N ⇒ₜ R)) (k : Thread A N) : Thread A N where
  val n := .recursor (a.val n) (f.val n) (k.val n)
  stable := by
    filter_upwards [a.stable, f.stable, k.stable] with n ha hf hk
    rw [Term.subst, ha, hf, hk]

theorem holds_induction {e : Assignment C.tower Γ} {p : Form (N::Γ)} (a : QF p)
    (base : C.Holds (Assignment.cons tzero e) p)
    (step : ∀ i : Thread C.tower N, C.Holds (Assignment.cons i e) p →
      C.Holds (Assignment.cons (tsucc i) e) p) (i : Thread C.tower N) :
    C.Holds (Assignment.cons i e) p := by
  have d := Diagram.proof (C := C) (e := e) (H := [])
    (p := .imp (p.inst .zero) (.imp (.all N (.imp p (p.subst advance))) (.all N p)))
    (Derive.inductionScheme a) (by simp)
  rw [Diagram.holds_imp, Diagram.holds_inst, Diagram.holds_imp,
    Diagram.holds_all (C := C) (σ := N) (.inl rfl),
    Diagram.holds_all (C := C) (σ := N) (.inl rfl)] at d
  refine d base ?_ i
  intro k
  rw [Diagram.holds_imp, Diagram.holds_subst]
  have eq : @Eq (Assignment C.tower (N::Γ))
      (Assignment.pull (Assignment.cons k e) advance) (Assignment.cons (tsucc k) e) := by
    funext _ v
    cases v <;> rfl
  rw [eq]
  exact step k

theorem iter_zero (a : Thread C.tower N) (f : Thread C.tower (N ⇒ₜ R)) :
    Seen C (iter a f tzero) a :=
  Eventually.of_forall fun n => Observe.of_equation (.recZero (a.val n) (f.val n))

theorem iter_step (a : Thread C.tower N) (f : Thread C.tower (N ⇒ₜ R)) (k : Thread C.tower N) :
    Seen C (iter a f (tsucc k)) ((f.app k).app (iter a f k)) :=
  Eventually.of_forall fun n => Observe.of_equation (.recStep (a.val n) (f.val n) (k.val n))

theorem iter_congr {a b i j : Thread C.tower N} {f g : Thread C.tower (N ⇒ₜ R)}
    (ab : Seen C a b) (fg : ∀ k y, Seen C ((f.app k).app y) ((g.app k).app y))
    (ij : Seen C i j) : Seen C (iter a f i) (iter b g j) := by
  let e : Assignment C.tower [N, N, N ⇒ₜ R, N ⇒ₜ R] :=
    Assignment.cons a (Assignment.cons b (Assignment.cons f (Assignment.cons g
      (fun v => nomatch v : Assignment C.tower []))))
  let p : Form [N, N, N, N ⇒ₜ R, N ⇒ₜ R] :=
    .eq (.recursor (.var (.succ .zero)) (.var (.succ (.succ (.succ .zero)))) (.var .zero))
      (.recursor (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ (.succ .zero)))))
        (.var .zero))
  have test (k : Thread C.tower N) :
      C.Holds (Assignment.cons k e) p ↔ Seen C (iter a f k) (iter b g k) :=
    ⟨fun h => Seen.of_eq h, fun h => h.test⟩
  have base := (test tzero).mpr ((iter_zero a f).trans (ab.trans (iter_zero b g).symm))
  have step (k : Thread C.tower N) (h : C.Holds (Assignment.cons k e) p) :
      C.Holds (Assignment.cons (tsucc k) e) p := by
    rw [test] at h ⊢
    exact (iter_step a f k).trans (((fg k _).trans (h.arg (g.app k))).trans
      (iter_step b g k).symm)
  apply ((test i).mp (holds_induction (.eq _ _) base step i)).trans
  filter_upwards [ij] with n h
  have d := h.map (.recursor (b.val n).wk (g.val n).wk (.var .zero))
  change Observe rules (C.stage n).hyp
    (.recursor ((b.val n).wk.inst (i.val n)) ((g.val n).wk.inst (i.val n)) (i.val n))
    (.recursor ((b.val n).wk.inst (j.val n)) ((g.val n).wk.inst (j.val n)) (j.val n)) at d
  simp only [Term.drop_wk] at d
  exact d

end Idempotent_Ultrafilters.Higher.Lambda.Low
