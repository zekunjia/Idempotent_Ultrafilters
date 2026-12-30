module

public import Idempotent_Ultrafilters.ArityCompileSyntax

/-!
# Numerical packing for the fixed-height compiler

Packing is by iterated pairing with an explicit terminal zero. The
retraction is proved for every arithmetic program model. In particular,
the argument does not replace a program by a chosen representative of
its standard extension.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Arity

open PRCode PRCode.Vocabulary

variable {A : Type} {n : ℕ} {Γ Δ : Ctx} {C : Chain .recursion}

def pack (M : Model A) : {n : ℕ} → (Fin n → A) → A
  | 0, _ => M.zero
  | _+1, x => M.pair (x 0) (pack M (Fin.tail x))

def project : {n : ℕ} → Fin n → PRCode 1
  | 0, i => Fin.elim0 i
  | _+1, i => Fin.cases PRCode.left (fun j => (project j).at1 PRCode.right) i

theorem retract {M : Model A} (h : M.Arithmetic) (x : Fin n → A) (i : Fin n) :
    M.unary (project i) (pack M x) = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact h.left_pair _ _
    | succ j =>
      change M.unary ((project j).at1 PRCode.right) (M.pair (x 0) (pack M (Fin.tail x))) = _
      rw [Model.unary,M.run_at1]
      change M.unary (project j) (M.right (M.pair (x 0) (pack M (Fin.tail x)))) = _
      rw [h.right_pair]
      exact ih (Fin.tail x) j

def unary (p : PRCode n) : PRCode 1 := .comp p project

theorem unary_pack {M : Model A} (h : M.Arithmetic) (p : PRCode n) (x : Fin n → A) :
    M.unary (unary p) (pack M x) = M.run p x := by
  rw [Model.unary,unary,M.run_comp]
  exact congrArg (M.run p) (funext (retract h x))

def tuple : {n : ℕ} → (Fin n → Term Γ N) → Term Γ N
  | 0, _ => .zero
  | _+1, x => .app (.app (.bin Primrec₂.natPair) (x 0)) (tuple (Fin.tail x))

theorem ar_tuple {x : Fin n → Term Γ N} (h : ∀ i, ArTerm (x i)) : ArTerm (tuple x) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .bin _ (h 0) (ih (x := Fin.tail x) fun i => h i.succ)

theorem subst_tuple (x : Fin n → Term Γ N) (ρ : Subst Γ Δ) :
    (tuple x).subst ρ = tuple (fun i => (x i).subst ρ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tuple,Term.subst,ih]
    rfl

theorem tuple_value (x : Fin n → Term Γ N) (e : Assignment C.tower Γ) :
    C.val e ((tuple x).expand TreeCode.language) =
      pack C.programs (fun i => C.val e ((x i).expand TreeCode.language)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tuple,pack,expanded_binary labels,(labels.implements C).as_pair labels_tree.toCore,ih]
    rfl

private theorem supply_expand (L : Expansion) (k : ℕ) (t : Term Γ (RecOnly.arity k))
    (x : Fin k → Term Γ N) :
    (supply k t x).expand L = supply k (t.expand L) (fun i => (x i).expand L) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _ (Fin.tail x)

theorem expand_call (p : PRCode n) (x : Fin n → Term Γ N) (L : Expansion) :
    (p.call x).expand L = p.call (fun i => (x i).expand L) := by
  have h : (Term.inject Γ p.compile).Unindexed :=
    (p.compile_recOnly.rename (Δ := Γ) (fun v => nomatch v)).unindexed
  rw [call,supply_expand,Term.expand_of_unindexed L h]
  rfl

def machine (Γ : Ctx) (p : PRCode 1) : Term Γ R := Term.inject Γ p.compile

theorem machine_wk {σ : Ty} (p : PRCode 1) :
    (machine Γ p).wk = machine (σ::Γ) p := by
  unfold machine
  unfold Term.wk Term.inject
  erw [Term.rename_rename]
  congr 1
  funext _ v
  exact nomatch v

theorem evaluate (p : PRCode n) (x : Fin n → Term Γ N) (e : Assignment C.tower Γ) :
    C.val e (((machine Γ (unary p)).app (tuple x)).expand TreeCode.language) =
      C.programs.run p (fun i => C.val e ((x i).expand TreeCode.language)) := by
  change C.val e (((unary p).call (fun _ => tuple x)).expand TreeCode.language) = _
  rw [expand_call,val_call]
  simp only [tuple_value]
  refine Eq.trans ?_ (unary_pack C.programs_arithmetic p _)
  apply congrArg (C.programs.run (unary p))
  funext i
  fin_cases i
  rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Arity
