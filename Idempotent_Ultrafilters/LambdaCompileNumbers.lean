module

public import Idempotent_Ultrafilters.LambdaCompileAddress
public import Idempotent_Ultrafilters.LambdaInvariance
public import Idempotent_Ultrafilters.LambdaDisagreement

/-! # Uniform numerical expressions in the parameter variables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode

open PRCode.Vocabulary
noncomputable section

variable {Γ Δ : Ctx} {σ : Ty}

noncomputable def assign (C : Chain .recursion) : {Γ : Ctx} → Args C Γ → Assignment C.tower Γ
  | [], _ => C.emptyAssignment
  | _::_, a => Assignment.cons (repr C a.2) (assign C a.1)

theorem embed_assign (C : Chain .recursion) (a : Args C Γ) (v : Var Γ σ) :
    embed C (assign C a v) = coord C v a := by
  induction v with
  | zero => exact embed_repr C a.2
  | succ _ ih => exact ih a.1

def tuple (C : Chain .recursion) : {Γ : Ctx} → Assignment C.tower Γ → Args C Γ
  | [], _ => ()
  | _::_, e => (tuple C (fun v => e v.succ),embed C (e .zero))

theorem coord_tuple (C : Chain .recursion) (e : Assignment C.tower Γ) (v : Var Γ σ) :
    coord C v (tuple C e) = embed C (e v) := by
  induction v with
  | zero => rfl
  | succ _ ih => exact ih (fun v => e v.succ)

abbrev NumFn (Γ : Ctx) := (C : Chain .recursion) → Args C Γ → C.Num
abbrev Test (Γ : Ctx) := (C : Chain .recursion) → Args C Γ → Elem C R → Prop

/-- One first-order numerical term works in every chain. -/
def Scalar (Γ : Ctx) (f : NumFn Γ) :=
  ∃ t : Term Γ N, ArTerm t ∧ ∀ C : Chain .recursion, ∀ a : Args C Γ, C.val (assign C a) (t.expand language) = f C a

def Pull (Γ Δ : Ctx) (s : (C : Chain .recursion) → Args C Δ → Args C Γ) :=
  (∀ v : Var Γ N, Scalar Δ fun C a => coord C v (s C a)) ∧
  (∀ v : Var Γ R, ∃ w : Var Δ R, ∀ C a, coord C v (s C a) = coord C w a)

namespace Scalar

variable {f g : NumFn Γ}

theorem congr (a : Scalar Γ f) (e : ∀ C v, f C v = g C v) : Scalar Γ g :=
  (show f = g from funext fun C => funext (e C)) ▸ a

theorem var (v : Var Γ N) : Scalar Γ fun C a => coord C v a :=
  ⟨_,.var v,fun C a => embed_assign C a v⟩

theorem last : Scalar (N::Γ) fun _ a => a.2 := .var .zero

theorem zero : Scalar Γ fun C _ => C.zero := ⟨_,.zero,fun _ _ => rfl⟩

theorem succ (a : Scalar Γ f) : Scalar Γ fun C v => C.succ (f C v) := by
  obtain ⟨t,h,e⟩ := a
  exact ⟨_,.succ h,fun C v => (C.val_succ _).trans (congrArg C.succ (e C v))⟩

theorem unary (a : Scalar Γ f) {u : ℕ → ℕ} (hu : Primrec u) :
    Scalar Γ fun C v => (labels.carrier C).unary hu (f C v) := by
  obtain ⟨t,h,e⟩ := a
  exact ⟨_,.prim hu h,fun C v =>
    (expanded_unary labels hu t).trans (congrArg ((labels.carrier C).unary hu) (e C v))⟩

theorem binary (a : Scalar Γ f) {u : ℕ → ℕ → ℕ} (hu : Primrec₂ u) (b : Scalar Γ g) :
    Scalar Γ fun C v => (labels.carrier C).binary hu (f C v) (g C v) := by
  obtain ⟨t,h,e⟩ := a
  obtain ⟨r,d,m⟩ := b
  exact ⟨_,.bin hu h d,fun C v =>
    (expanded_binary labels hu t r).trans (congrArg₂ ((labels.carrier C).binary hu) (e C v) (m C v))⟩

theorem read (v : Var Γ R) (a : Scalar Γ f) :
    Scalar Γ fun C x => apply C (coord C v x) (f C x) := by
  obtain ⟨t,h,e⟩ := a
  exact ⟨_,.read v h,fun C x => congrArg₂ (apply C) (embed_assign C x v) (e C x)⟩

theorem wk (a : Scalar Γ f) : Scalar (σ::Γ) fun C v => f C v.1 := by
  obtain ⟨t,h,e⟩ := a
  exact ⟨_,h.wk,fun C x => by
    rw [Term.expand_wk]
    exact (Chain.val_wk (t.expand language) (repr C x.2)).trans (e C x.1)⟩

theorem pre (a : Scalar Γ f) {s : (C : Chain .recursion) → Args C Δ → Args C Γ} (b : Pull Γ Δ s) :
    Scalar Δ fun C v => f C (s C v) := by
  obtain ⟨t,d,e⟩ := a
  refine Scalar.congr (f := fun C x => C.val (assign C (s C x)) (t.expand language)) ?_ (fun C x => e C _)
  clear e
  induction d with
  | var v => exact (b.1 v).congr (fun C x => (embed_assign C _ v).symm)
  | zero => exact zero
  | succ _ ih => exact ih.succ.congr (fun _ _ => (Chain.val_succ _).symm)
  | prim h _ ih => exact (ih.unary h).congr fun _ _ => (expanded_unary labels h _).symm
  | bin h _ _ ih jh => exact (ih.binary h jh).congr fun _ _ => (expanded_binary labels h _ _).symm
  | read v _ ih =>
    obtain ⟨w,r⟩ := b.2 v
    exact (ih.read w).congr fun C x =>
      congrArg (fun u => apply C u _) ((embed_assign C _ v).trans (r C x)).symm

end Scalar

theorem drop_pull : Pull Γ (σ::Γ) (fun _ v => v.1) :=
  ⟨fun v => (Scalar.var v).wk,fun v => ⟨v.succ,fun _ _ => rfl⟩⟩

theorem Pull.cons {s : (C : Chain .recursion) → Args C Δ → Args C Γ} (d : Pull Γ Δ s)
    {a : NumFn Δ} (t : Scalar Δ a) : Pull (N::Γ) Δ fun C x => (s C x,a C x) := by
  constructor
  · intro v
    cases v with
    | zero => exact t
    | succ v => exact d.1 v
  · intro v
    cases v with
    | succ v => exact d.2 v

theorem Pull.wk {s : (C : Chain .recursion) → Args C Δ → Args C Γ} (d : Pull Γ Δ s) :
    Pull Γ (σ::Δ) fun C x => s C x.1 := by
  refine ⟨fun v => (d.1 v).wk,fun v => ?_⟩
  obtain ⟨w,b⟩ := d.2 v
  exact ⟨w.succ,fun C a => b C a.1⟩

end
end Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode
