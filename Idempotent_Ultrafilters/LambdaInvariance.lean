module

public import Idempotent_Ultrafilters.LambdaValueOps

/-!
# Independence from chosen representatives

A thread assignment carries more information than its values in the
quotient. Evaluation and satisfaction both factor through the assignment
of quotient values, including under abstraction and quantification.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {rules : ArithmeticRules}

noncomputable def repr (C : Chain rules) {σ : Ty} (x : Elem C σ) : Thread C.tower σ :=
  (embed_surjective C σ x).choose

@[simp] theorem embed_repr (C : Chain rules) {σ : Ty} (x : Elem C σ) : embed C (repr C x) = x :=
  (embed_surjective C σ x).choose_spec

namespace Chain

variable {C : Chain rules} {Γ : Ctx} {τ : Ty} {e f : Assignment C.tower Γ}

theorem cons_congr (h : ∀ {σ} (v : Var Γ σ), embed C (e v) = embed C (f v))
    {a b : Thread C.tower τ} (d : embed C a = embed C b) :
    ∀ {σ} (v : Var (τ :: Γ) σ), embed C (Assignment.cons a e v) =
      embed C (Assignment.cons b f v) := by
  intro σ v
  cases v with
  | zero => exact d
  | succ v => exact h v

theorem val_congr (h : ∀ {σ} (v : Var Γ σ), embed C (e v) = embed C (f v))
    (t : Term Γ τ) : C.val e t = C.val f t := by
  induction t with
  | var v => exact h v
  | zero | prim | bin => rfl
  | succ t ih => rw [val_succ,val_succ,ih h]
  | app u t ih jh => rw [val_app,val_app,ih h,jh h]
  | recursor a u t ih jh kh => rw [val_recursor,val_recursor,ih h,jh h,kh h]
  | lam t ih =>
    apply Chain.funext
    intro x
    rw [← embed_repr C x,val_lam,val_lam]
    exact ih (cons_congr h rfl)

theorem holds_congr (h : ∀ {σ} (v : Var Γ σ), embed C (e v) = embed C (f v))
    (p : Form Γ) : C.Holds e p ↔ C.Holds f p := by
  induction p with
  | eq x y => rw [holds_eq,holds_eq,val_congr h x,val_congr h y]
  | bot => exact iff_of_false holds_bot holds_bot
  | imp p q ih jh => rw [holds_imp,holds_imp,ih h,jh h]
  | and p q ih jh => rw [holds_and,holds_and,ih h,jh h]
  | all τ p ih =>
    rw [holds_all,holds_all]
    exact forall_congr' fun _ => ih (cons_congr h rfl)
  | ex τ p ih =>
    rw [holds_ex,holds_ex]
    exact exists_congr fun _ => ih (cons_congr h rfl)

theorem exists_num {e : Assignment C.tower Γ} {p : Form (N::Γ)} :
    C.Holds e (.ex N p) ↔ ∃ n : C.Num, C.Holds (Assignment.cons (repr C n) e) p := by
  rw [Chain.holds_ex]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨embed C x,(Chain.holds_congr
      (Chain.cons_congr (fun _ => rfl) (embed_repr C (embed C x))) p).mpr h⟩
  · rintro ⟨x,h⟩
    exact ⟨_,h⟩

theorem all_num {e : Assignment C.tower Γ} {p : Form (N::Γ)} :
    C.Holds e (.all N p) ↔ ∀ n : C.Num, C.Holds (Assignment.cons (repr C n) e) p := by
  rw [Chain.holds_all]
  exact ⟨fun h n => h _,fun h x => (Chain.holds_congr
    (Chain.cons_congr (fun _ => rfl) (embed_repr C (embed C x))) p).mp (h _)⟩

end Chain

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
