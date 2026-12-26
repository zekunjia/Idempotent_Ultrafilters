module

public import Idempotent_Ultrafilters.LambdaRegister
public import Idempotent_Ultrafilters.LambdaInvariance
public import Idempotent_Ultrafilters.LambdaSearchLimit
public import Idempotent_Ultrafilters.LambdaFrameCore

/-! # Induction tests and two numerical inputs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Chain} {e : Assignment C.tower Γ}

noncomputable def instanceAt (e : Assignment C.tower Γ) (p : Form (N::Γ)) (i : C.Num) : Prop :=
  C.Holds (Assignment.cons (repr C i) e) p

theorem holds_instance (p : Form (N::Γ)) (i : Thread C.tower N) :
    C.Holds (Assignment.cons i e) p ↔ instanceAt e p (embed C i) :=
  holds_congr (cons_congr (fun _ => rfl) (embed_repr C _).symm) p

theorem holds_scheme (p : Form (N::Γ)) :
    C.Holds e (inductionScheme p) ↔
      (instanceAt e p C.zero → (∀ i, instanceAt e p i → instanceAt e p (C.succ i)) →
        ∀ i, instanceAt e p i) := by
  rw [inductionScheme,holds_imp,holds_imp,holds_inst,holds_instance,holds_all,holds_all,
    (embed_surjective C N).forall]
  apply imp_congr Iff.rfl
  apply imp_congr
  · apply forall_congr'
    intro i
    rw [holds_imp,holds_instance,holds_subst]
    apply imp_congr Iff.rfl
    apply holds_congr
    intro t v
    cases v with
    | succ v => rfl
    | zero =>
      change C.val (Assignment.cons i e) (.succ (.var .zero)) =
        embed C (repr C (C.succ (embed C i)))
      rw [val_succ,embed_repr]
      rfl
  · rw [(embed_surjective C N).forall]
    exact forall_congr' fun i => holds_instance p i

def pairTest (e : Assignment C.tower Γ) (p : Form (N::N::Γ)) (i y : C.Num) :=
  instanceAt (Assignment.cons (repr C i) e) p y

theorem holds_pairTest (p : Form (N::N::Γ)) (i y : Thread C.tower N) :
    C.Holds (Assignment.cons y (Assignment.cons i e)) p ↔
      pairTest e p (embed C i) (embed C y) :=
  holds_congr (cons_congr (cons_congr (fun _ => rfl) (embed_repr C _).symm)
    (embed_repr C _).symm) p

theorem instance_ex (p : Form (N::N::Γ)) (i : C.Num) :
    instanceAt e (.ex N p) i ↔ ∃ y, pairTest e p i y := by
  rw [instanceAt,holds_ex,(embed_surjective C N).exists]
  exact exists_congr fun y => holds_instance p y

def bindTwo (x y : Term (N::N::Γ) N) : Subst (N::N::Γ) (N::N::Γ)
  | _, .zero => y
  | _, .succ .zero => x
  | _, .succ (.succ v) => .var (.succ (.succ v))

theorem test_bind (p : Form (N::N::Γ)) (x y : Term (N::N::Γ) N) (i j : Thread C.tower N) :
    C.Holds (Assignment.cons j (Assignment.cons i e)) (p.subst (bindTwo x y)) ↔
      pairTest e p (C.val (Assignment.cons j (Assignment.cons i e)) x)
        (C.val (Assignment.cons j (Assignment.cons i e)) y) := by
  rw [holds_subst]
  apply holds_congr
  intro t v
  cases v with
  | zero => exact (embed_repr C _).symm
  | succ v =>
    cases v with
    | zero => exact (embed_repr C _).symm
    | succ v => cases t <;> rfl

def transition (p : Form (N::N::Γ)) : Form (N::N::Γ) :=
  let z : Term (N::N::Γ) N := .var (.succ .zero)
  let i := Term.app (.prim (Primrec.fst.comp Primrec.unpair)) z
  let y := Term.app (.prim (Primrec.snd.comp Primrec.unpair)) z
  .imp (p.subst (bindTwo i y)) (p.subst (bindTwo i.succ (.var .zero)))

theorem transition_iff (p : Form (N::N::Γ)) (z j : Thread C.tower N) :
    C.Holds (Assignment.cons j (Assignment.cons z e)) (transition p) ↔
      (pairTest e p (C.frame.left (embed C z)) (C.frame.right (embed C z)) →
        pairTest e p (C.succ (C.frame.left (embed C z))) (embed C j)) := by
  rw [transition,holds_imp,test_bind,test_bind,val_succ]
  rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
