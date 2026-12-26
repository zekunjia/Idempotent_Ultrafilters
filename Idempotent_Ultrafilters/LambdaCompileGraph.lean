module

public import Idempotent_Ultrafilters.LambdaCompileBoth

/-!
# Factoring input-dependent terms through numerical graphs

Each intermediate value receives its own existential witness. The only
remaining references to the input are single-coordinate tests with
indices calculated from parameters and witnesses.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode

open PRCode.Vocabulary
noncomputable section

abbrev EnvMap (Γ Δ : Ctx) := (C : Chain .recursion) → Args C Δ → Elem C R → Args C Γ

/-- Numerical variables depend only on parameters. Each real variable is
either a parameter or the designated input. -/
structure Parameters (Γ Δ : Ctx) (s : EnvMap Γ Δ) : Prop where
  num : ∀ v : Var Γ N, ∃ f, Scalar Δ f ∧ ∀ C a X, coord C v (s C a X) = f C a
  real : ∀ v : Var Γ R, (∀ C a X, coord C v (s C a X) = X) ∨
    ∃ w : Var Δ R, ∀ C a X, coord C v (s C a X) = coord C w a

variable {Γ Δ : Ctx} {s : EnvMap Γ Δ}

theorem input : Parameters (R::Γ) Γ fun _ a X => (a,X) := by
  constructor
  · intro v
    cases v with
    | succ v => exact ⟨_,Scalar.var v,fun _ _ _ => rfl⟩
  · intro v
    cases v with
    | zero => exact .inl (fun _ _ _ => rfl)
    | succ v => exact .inr ⟨v,fun _ _ _ => rfl⟩

theorem Parameters.wk (d : Parameters Γ Δ s) :
    Parameters Γ (N::Δ) fun C a X => s C a.1 X := by
  constructor
  · intro v
    obtain ⟨_,t,e⟩ := d.num v
    exact ⟨_,t.wk,fun C a X => e C a.1 X⟩
  · intro v
    rcases d.real v with e|⟨w,e⟩
    · exact .inl fun C a X => e C a.1 X
    · exact .inr ⟨w.succ,fun C a X => e C a.1 X⟩

theorem Parameters.lift (d : Parameters Γ Δ s) :
    Parameters (N::Γ) (N::Δ) fun C a X => (s C a.1 X,a.2) := by
  constructor
  · intro v
    cases v with
    | zero => exact ⟨_,Scalar.last,fun _ _ _ => rfl⟩
    | succ v => exact d.wk.num v
  · intro v
    cases v with
    | succ v => exact d.wk.real v

theorem term_graph {t : Term Γ N} (ht : ArTerm t) (d : Parameters Γ Δ s)
    {f : NumFn Δ} (a : Scalar Δ f) :
    Both Δ fun C v X => C.val (assign C (s C v X)) (t.expand language) = f C v := by
  induction ht generalizing Δ with
  | var v =>
    obtain ⟨_,b,e⟩ := d.num v
    exact (Both.eq b a).congr fun C x X => by rw [Term.expand,Chain.val_var,embed_assign,e]
  | zero => exact Both.eq Scalar.zero a
  | succ _ ih =>
    refine ((ih d.wk Scalar.last).conj (Both.eq Scalar.last.succ a.wk)).ex.congr ?_
    intro C v X
    rw [Term.expand,Chain.val_succ]
    simp
  | prim h _ ih =>
    refine ((ih d.wk Scalar.last).conj (Both.eq (Scalar.last.unary h) a.wk)).ex.congr ?_
    intro C v X
    rw [expanded_unary]
    simp only [exists_eq_left']
  | bin h _ _ ih jh =>
    have right := ((jh d.wk.wk Scalar.last).conj
      (Both.eq (Scalar.last.wk.binary h Scalar.last) a.wk.wk)).ex
    refine ((ih d.wk Scalar.last).conj right).ex.congr ?_
    intro C v X
    rw [expanded_binary]
    simp only [exists_eq_left']
  | read v _ ih =>
    have j := ih d.wk Scalar.last
    rcases d.real v with e|⟨w,e⟩
    · refine (j.conj (Both.read Scalar.last a.wk)).ex.congr ?_
      intro C x X
      rw [Term.expand,Term.expand,Chain.val_app,Chain.val_var,embed_assign,e]
      simp
    · refine (j.conj (Both.eq (Scalar.last.read w.succ) a.wk)).ex.congr ?_
      intro C x X
      rw [Term.expand,Term.expand,Chain.val_app,Chain.val_var,embed_assign,e]
      simp only [exists_eq_left']
      rfl

theorem formula {p : Form Γ} (hp : Arithmetic p) (d : Parameters Γ Δ s) :
    Both Δ fun C a X => C.Holds (assign C (s C a X)) (p.expand language) := by
  induction hp generalizing Δ with
  | eq h g =>
    refine ((term_graph h d.wk Scalar.last).conj (term_graph g d.wk Scalar.last)).ex.congr ?_
    intro C v X
    rw [Form.expand,Chain.holds_eq]
    simp only [exists_eq_left']
    exact eq_comm
  | bot =>
    exact (Both.atom Scalar.zero.succ).congr fun C _ _ =>
      iff_of_false (C.succ_ne_zero _) Chain.holds_bot
  | imp _ _ ih jh => exact ((ih d).imp (jh d)).congr fun _ _ _ => Chain.holds_imp.symm
  | and _ _ ih jh => exact ((ih d).conj (jh d)).congr fun _ _ _ => Chain.holds_and.symm
  | all _ ih => exact (ih d.lift).all.congr fun _ _ _ => by rw [Form.expand,Chain.all_num]; rfl
  | ex _ ih => exact (ih d.lift).ex.congr fun _ _ _ => by rw [Form.expand,Chain.exists_num]; rfl

end
end Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode
